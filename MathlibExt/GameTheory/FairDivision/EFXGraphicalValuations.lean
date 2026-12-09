/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.FairDivision.PartialEFXAllocation
public import Mathlib.Data.Sym.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith

/-!
# EFX allocations exist for graphical valuations

WORK IN PROGRESS
-/

set_option autoImplicit false

namespace MathlibExt.GameTheory.FairDivision.EFXGraphicalValuations

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The complete graph -/

-- The edges of the complete graph on the agents.
private abbrev Edge (ι : Type*) := {s : Sym2 ι // ¬ s.IsDiag}

private instance : Fintype (Edge ι) := Subtype.fintype _

section Core

variable (w : ι → Finset (Edge ι) → ℝ)

-- The bundle of agent `a` in a partial allocation `own`, where `own e = none` leaves `e`
-- unallocated.
private def B (own : Edge ι → Option ι) (a : ι) : Finset (Edge ι) :=
  univ.filter fun e => own e = some a

-- The unallocated edges at agent `a`.
private def U (own : Edge ι → Option ι) (a : ι) : Finset (Edge ι) :=
  univ.filter fun e => own e = none ∧ a ∈ e.1

-- Agent `a` is envied.
private def Env (own : Edge ι → Option ι) (a : ι) : Prop :=
  ∃ b, w b (B own b) < w b (B own a)

-- `own` gives every edge to one of its endpoints, if to anyone.
private def IsOrient (own : Edge ι → Option ι) : Prop :=
  ∀ e a, own e = some a → a ∈ e.1

private def IsEFX (own : Edge ι → Option ι) : Prop :=
  ∀ a b, ∀ g ∈ B own b, w a ((B own b).erase g) ≤ w a (B own a)

-- Every agent values its bundle at least as much as each unallocated edge at it.
private def P2 (own : Edge ι → Option ι) : Prop :=
  ∀ a, ∀ e ∈ U own a, w a {e} ≤ w a (B own a)

-- Every envied agent values its bundle at least as much as all unallocated edges at it.
private def P3 (own : Edge ι → Option ι) : Prop :=
  ∀ a, Env w own a → w a (U own a) ≤ w a (B own a)

-- `k` is safe for `i`: unenvied, and `i` would not envy it even with all of `i`'s unallocated
-- edges added.
private def Safe (own : Edge ι → Option ι) (i k : ι) : Prop :=
  ¬ Env w own k ∧ w i (B own k ∪ U own i) ≤ w i (B own i)

-- Every unallocated edge between two envied agents has an agent safe for both.
private def P4 (own : Edge ι → Option ι) : Prop :=
  ∀ e : Edge ι, own e = none → (∀ x ∈ e.1, Env w own x) → ∃ k, ∀ x ∈ e.1, Safe w own x k

-- The invariant of the process: violations of property (2) point at unenvied agents that do not
-- want the edge.
private def K2 (own : Edge ι → Option ι) : Prop :=
  ∀ a, ∀ e ∈ U own a, w a (B own a) < w a {e} →
    ∀ x ∈ e.1, x ≠ a → w x {e} ≤ w x (B own x) ∧ ¬ Env w own x

-- An unenvied agent holds a single edge whose endpoints are unenvied.
private def Special (own : Edge ι → Option ι) : Prop :=
  ∃ k e, B own k = {e} ∧ ¬ Env w own k ∧ ∀ x ∈ e.1, ¬ Env w own x

private def Phi (own : Edge ι → Option ι) : ℝ := ∑ a, w a (B own a)

-- Agent `a` takes the unallocated edge `e` and gives up its bundle.
private def inner (own : Edge ι → Option ι) (a : ι) (e : Edge ι) : Edge ι → Option ι :=
  fun g => if g = e then some a else if own g = some a then none else own g

-- Agent `i` takes its unallocated edges and gives up its bundle.
private def outer (own : Edge ι → Option ι) (i : ι) : Edge ι → Option ι :=
  fun g => if g ∈ U own i then some i else if own g = some i then none else own g

variable {w}

section Values

variable (hw : ∀ i, Monotone (w i)) (hirr : ∀ i (e : Edge ι) S, i ∉ e.1 → w i (insert e S) = w i S)
include hirr

private theorem w_union_irrel (i : ι) (R : Finset (Edge ι)) :
    ∀ T : Finset (Edge ι), (∀ e ∈ T, i ∉ e.1) → w i (R ∪ T) = w i R := by
  intro T
  induction T using Finset.induction_on with
  | empty => intro; simp
  | insert e T he ih =>
    intro hT
    rw [union_insert, hirr i e _ (hT e (mem_insert_self e T))]
    exact ih fun x hx => hT x (mem_insert_of_mem hx)

-- An agent's value depends only on the edges at it.
private theorem w_congr (i : ι) {S T : Finset (Edge ι)}
    (h : ∀ e, i ∈ e.1 → (e ∈ S ↔ e ∈ T)) : w i S = w i T := by
  have key : ∀ S : Finset (Edge ι), w i S = w i (S.filter fun e => i ∈ e.1) := fun S => by
    have := w_union_irrel hirr i (S.filter fun e => i ∈ e.1) (S.filter fun e => i ∉ e.1)
      (fun e he => (mem_filter.1 he).2)
    rw [filter_union_filter_not_eq] at this
    exact this
  rw [key S, key T]
  congr 1
  ext e
  simp only [mem_filter]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(h e h2).1 h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(h e h2).2 h1, h2⟩

end Values

-- The edge between two distinct agents.
private def edgeOf (a b : ι) (h : a ≠ b) : Edge ι := ⟨s(a, b), by simpa using h⟩

omit [Fintype ι] in
private theorem eq_edgeOf {a b : ι} (h : a ≠ b) {e : Edge ι} (ha : a ∈ e.1) (hb : b ∈ e.1) :
    e = edgeOf a b h := by
  apply Subtype.ext
  exact (Sym2.mem_and_mem_iff h).1 ⟨ha, hb⟩

private theorem mem_B {own : Edge ι → Option ι} {a : ι} {e : Edge ι} :
    e ∈ B own a ↔ own e = some a := by
  simp [B]

private theorem mem_U {own : Edge ι → Option ι} {a : ι} {e : Edge ι} :
    e ∈ U own a ↔ own e = none ∧ a ∈ e.1 := by
  simp [U]

section Park

variable (hw : ∀ i, Monotone (w i)) (hirr : ∀ i (e : Edge ι) S, i ∉ e.1 → w i (insert e S) = w i S)
include hw hirr

-- The source's Lemma 13: a partial EFX orientation with properties (2) and (4) extends to a
-- complete EFX allocation, by giving each unallocated edge to an unenvied endpoint, or else to an
-- agent safe for both endpoints.
private theorem exists_complete {own : Edge ι → Option ι} (hor : IsOrient own)
    (hefx : IsEFX w own) (h2 : P2 w own) (h4 : P4 w own) :
    ∃ A : Edge ι → ι, ∀ a b, ∀ g ∈ univ.filter (fun e => A e = b),
      w a ((univ.filter fun e => A e = b).erase g) ≤ w a (univ.filter fun e => A e = a) := by
  classical
  let park : Edge ι → ι := fun e =>
    if h : ∃ x ∈ e.1, ¬ Env w own x then Classical.choose h
    else if h' : ∃ k, ∀ x ∈ e.1, Safe w own x k then Classical.choose h'
    else (Quot.out e.1).1
  let A : Edge ι → ι := fun e => (own e).getD (park e)
  set T : ι → Finset (Edge ι) := fun b => univ.filter fun e => A e = b with hT
  have hA : ∀ e, A e = (own e).getD (park e) := fun e => rfl
  -- Parked edges go to unenvied agents.
  have hpark : ∀ e, own e = none → ¬ Env w own (park e) := by
    intro e he
    by_cases h : ∃ x ∈ e.1, ¬ Env w own x
    · simp only [park, h, ↓reduceDIte]
      exact (Classical.choose_spec h).2
    · have h' : ∃ k, ∀ x ∈ e.1, Safe w own x k := by
        push Not at h
        exact h4 e he h
      simp only [park, h, h', ↓reduceDIte]
      exact ((Classical.choose_spec h') (Quot.out e.1).1 (Sym2.out_fst_mem e.1)).1
  have hBT : ∀ b, B own b ⊆ T b := fun b e he => by
    simp only [hT, mem_filter, mem_univ, true_and, hA, mem_B.1 he, Option.getD_some]
  refine ⟨A, fun a b g hg => ?_⟩
  have hmonoT : w a ((T b).erase g) ≤ w a (T b) := hw a (erase_subset g _)
  change w a ((T b).erase g) ≤ w a (T a)
  have haT : w a (B own a) ≤ w a (T a) := hw a (hBT a)
  by_cases hab : a = b
  · subst hab
    exact hmonoT
  by_cases henv : Env w own b
  · -- Nothing is parked at an envied agent.
    have hTB : T b = B own b := by
      ext e
      simp only [hT, mem_filter, mem_univ, true_and, mem_B, hA]
      cases he : own e with
      | none =>
        simp only [Option.getD_none, reduceCtorEq, iff_false]
        intro hpe
        exact hpark e he (hpe ▸ henv)
      | some c => simp
    have hg' : g ∈ B own b := by rw [← hTB]; exact hg
    rw [hTB]
    exact (hefx a b g hg').trans haT
  · suffices hle : w a (T b) ≤ w a (B own a) by linarith
    by_cases hs : ∃ e, own e = none ∧ a ∈ e.1 ∧ (¬ ∃ x ∈ e.1, ¬ Env w own x) ∧ park e = b
    · -- `b` holds a parked edge at `a` because it is safe for `a`.
      obtain ⟨e, he, hae, hno, hpe⟩ := hs
      have h' : ∃ k, ∀ x ∈ e.1, Safe w own x k := by
        push Not at hno
        exact h4 e he hno
      have hsafe : Safe w own a b := by
        have := (Classical.choose_spec h') a hae
        simp only [park, hno, h', ↓reduceDIte] at hpe
        rwa [hpe] at this
      calc w a (T b) = w a ((T b).filter fun e => a ∈ e.1) :=
            w_congr hirr a fun e he => by simp [he]
        _ ≤ w a (B own b ∪ U own a) := by
            apply hw a
            intro x hx
            simp only [hT, mem_filter, mem_univ, true_and, hA] at hx
            obtain ⟨hx1, hx2⟩ := hx
            cases hox : own x with
            | none => exact mem_union_right _ (mem_U.2 ⟨hox, hx2⟩)
            | some c =>
              rw [hox, Option.getD_some] at hx1
              exact mem_union_left _ (mem_B.2 (hx1 ▸ hox))
        _ ≤ w a (B own a) := hsafe.2
    · -- Otherwise only the edge between `a` and `b` matters.
      push Not at hs
      set e0 := edgeOf a b hab
      have hsub : (T b).filter (fun e => a ∈ e.1) ⊆ {e0} := by
        intro x hx
        simp only [hT, mem_filter, mem_univ, true_and, hA] at hx
        obtain ⟨hx1, hx2⟩ := hx
        rw [mem_singleton]
        cases hox : own x with
        | none =>
          rw [hox, Option.getD_none] at hx1
          by_cases hfree : ∃ y ∈ x.1, ¬ Env w own y
          · have hb : b ∈ x.1 := by
              have := (Classical.choose_spec hfree).1
              simp only [park, hfree, ↓reduceDIte] at hx1
              rwa [hx1] at this
            exact eq_edgeOf hab hx2 hb
          · push Not at hfree
            exact absurd hx1 (hs x hox hx2 hfree)
        | some c =>
          rw [hox, Option.getD_some] at hx1
          exact eq_edgeOf hab hx2 (hor x b (hx1 ▸ hox))
      have hcongr : w a (T b) = w a ((T b).filter fun e => a ∈ e.1) :=
        w_congr hirr a fun e he => by simp [he]
      rw [hcongr]
      rcases subset_singleton_iff.1 hsub with h0 | h0
      · rw [h0]
        exact hw a (empty_subset _)
      · rw [h0]
        have he0 : e0 ∈ T b := by
          have : e0 ∈ (T b).filter (fun e => a ∈ e.1) := by rw [h0]; exact mem_singleton_self _
          exact (mem_filter.1 this).1
        simp only [hT, mem_filter, mem_univ, true_and, hA] at he0
        cases ho : own e0 with
        | none =>
          exact h2 a e0 (mem_U.2 ⟨ho, by simp [e0, edgeOf]⟩)
        | some c =>
          rw [ho, Option.getD_some] at he0
          have hmem : e0 ∈ B own b := mem_B.2 (he0 ▸ ho)
          have h1 : w a {e0} ≤ w a (B own b) := hw a (singleton_subset_iff.2 hmem)
          have h2' : ¬ w a (B own a) < w a (B own b) := fun hlt => henv ⟨a, hlt⟩
          push Not at h2'
          linarith

end Park

section Steps

variable (hw : ∀ i, Monotone (w i)) (hirr : ∀ i (e : Edge ι) S, i ∉ e.1 → w i (insert e S) = w i S)
include hw hirr

omit hw in
-- If every edge of `T` at `x` is `e0`, then `x` values `T` as `T ∩ {e0}`.
private theorem w_eq_filter {x : ι} {T : Finset (Edge ι)} {e0 : Edge ι}
    (h : ∀ g ∈ T, x ∈ g.1 → g = e0) : w x T = w x (T.filter (· = e0)) :=
  w_congr hirr x fun g hg => by
    constructor
    · intro hgT
      exact mem_filter.2 ⟨hgT, h g hgT hg⟩
    · intro hgT
      exact (mem_filter.1 hgT).1

omit hw hirr in
private theorem B_at {own : Edge ι → Option ι} (hor : IsOrient own) {x b : ι} (hxb : x ≠ b) :
    ∀ g ∈ B own b, x ∈ g.1 → g = edgeOf x b hxb := fun g hg hx =>
  eq_edgeOf hxb hx (hor g b (mem_B.1 hg))

-- In an EFX orientation, an envied agent holds exactly the edge to an agent envying it.
private theorem env_single {own : Edge ι → Option ι} (hor : IsOrient own) (hefx : IsEFX w own)
    {b : ι} (henv : Env w own b) : ∃ x, ∃ hxb : x ≠ b,
      B own b = {edgeOf x b hxb} ∧ w x (B own x) < w x {edgeOf x b hxb} := by
  obtain ⟨x, hx⟩ := henv
  have hxb : x ≠ b := by
    rintro rfl
    exact lt_irrefl _ hx
  set e0 := edgeOf x b hxb
  have hval := w_eq_filter hirr (B_at hor hxb)
  have he0 : e0 ∈ B own b := by
    by_contra hne
    have : (B own b).filter (· = e0) = ∅ := by
      ext g
      simp only [mem_filter, notMem_empty, iff_false, not_and]
      rintro hg rfl
      exact hne hg
    rw [hval, this] at hx
    exact absurd (hw x (empty_subset _)) (not_le.2 hx)
  have hfil : (B own b).filter (· = e0) = {e0} := by
    ext g
    simp only [mem_filter, mem_singleton]
    constructor
    · exact fun h => h.2
    · rintro rfl
      exact ⟨he0, rfl⟩
  rw [hfil] at hval
  refine ⟨x, hxb, ?_, by rwa [hval] at hx⟩
  ext g
  rw [mem_singleton]
  constructor
  · intro hg
    by_contra hne
    have hle := hefx x b g hg
    have hval' : w x ((B own b).erase g) = w x {e0} := by
      rw [w_eq_filter hirr (fun g' hg' hx' => B_at hor hxb g' (mem_of_mem_erase hg') hx')]
      congr 1
      ext g'
      simp only [mem_filter, mem_erase, mem_singleton]
      constructor
      · exact fun h => h.2
      · rintro rfl
        exact ⟨⟨fun h => hne h.symm, he0⟩, rfl⟩
    rw [hval'] at hle
    rw [hval] at hx
    exact absurd hle (not_le.2 hx)
  · rintro rfl
    exact he0

omit hirr in
-- An orientation in which every envied agent holds at most one edge is EFX.
private theorem efx_of_single {own : Edge ι → Option ι}
    (h : ∀ b, Env w own b → ∀ g ∈ B own b, (B own b).erase g = ∅) : IsEFX w own := by
  intro a b g hg
  by_cases henv : Env w own b
  · rw [h b henv g hg]
    exact hw a (empty_subset _)
  · have : ¬ w a (B own a) < w a (B own b) := fun hlt => henv ⟨a, hlt⟩
    push Not at this
    exact (hw a (erase_subset g _)).trans this

omit hw hirr in
private theorem B_inner_self (own : Edge ι → Option ι) (a : ι) (e : Edge ι) :
    B (inner own a e) a = {e} := by
  ext g
  simp only [mem_B, inner, mem_singleton]
  by_cases hg : g = e
  · simp [hg]
  · simp only [hg, ↓reduceIte]
    split_ifs with h
    · simp
    · simpa using h

omit hw hirr in
private theorem B_inner_ne {own : Edge ι → Option ι} {a y : ι} {e : Edge ι} (hya : y ≠ a)
    (he : own e = none) : B (inner own a e) y = B own y := by
  ext g
  simp only [mem_B, inner]
  by_cases hg : g = e
  · subst hg
    simp [he, Ne.symm hya]
  · simp only [hg, ↓reduceIte]
    split_ifs with h
    · simp only [reduceCtorEq, false_iff]
      rw [h]
      simpa using Ne.symm hya
    · rfl

omit hw hirr in
private theorem inner_eq_none {own : Edge ι → Option ι} {a : ι} {e g : Edge ι} :
    inner own a e g = none ↔ g ≠ e ∧ (own g = none ∨ own g = some a) := by
  simp only [inner]
  by_cases hg : g = e
  · simp [hg]
  · simp only [hg, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
    split_ifs with h <;> simp [h]

omit hw hirr in
private theorem B_outer_self (own : Edge ι → Option ι) (i : ι) :
    B (outer own i) i = U own i := by
  ext g
  simp only [mem_B, outer]
  by_cases hg : g ∈ U own i
  · simp [hg]
  · simp only [hg, ↓reduceIte, iff_false]
    split_ifs with h
    · simp
    · exact h

omit hw hirr in
private theorem B_outer_ne {own : Edge ι → Option ι} {i y : ι} (hyi : y ≠ i) :
    B (outer own i) y = B own y := by
  ext g
  simp only [mem_B, outer]
  by_cases hg : g ∈ U own i
  · simp only [hg, ↓reduceIte, Option.some.injEq]
    have := (mem_U.1 hg).1
    simp only [this, reduceCtorEq, iff_false]
    exact Ne.symm hyi
  · simp only [hg, ↓reduceIte]
    split_ifs with h
    · simp only [reduceCtorEq, false_iff]
      rw [h]
      simpa using Ne.symm hyi
    · rfl

omit hw hirr in
private theorem outer_eq_none {own : Edge ι → Option ι} {i : ι} {g : Edge ι} :
    outer own i g = none ↔ g ∉ U own i ∧ (own g = none ∨ own g = some i) := by
  simp only [outer]
  by_cases hg : g ∈ U own i
  · simp [hg]
  · simp only [hg, ↓reduceIte, not_false_eq_true, true_and]
    split_ifs with h <;> simp [h]

-- After an inner step, only agents envied before can be envied, and `a` is not.
private theorem env_inner {own : Edge ι → Option ι} (hK2 : K2 w own) {a : ι} {e : Edge ι}
    (he : e ∈ U own a) (hlt : w a (B own a) < w a {e}) {y : ι}
    (hy : Env w (inner own a e) y) : y ≠ a ∧ Env w own y := by
  have hnone := (mem_U.1 he).1
  have hval : ∀ z, w z (B own z) ≤ w z (B (inner own a e) z) := fun z => by
    by_cases hz : z = a
    · subst hz
      rw [B_inner_self]
      exact hlt.le
    · rw [B_inner_ne hz hnone]
  obtain ⟨z, hz⟩ := hy
  by_cases hya : y = a
  · exfalso
    subst hya
    rw [B_inner_self] at hz
    have hzy : z ≠ y := by
      rintro rfl
      rw [B_inner_self] at hz
      exact lt_irrefl _ hz
    rw [B_inner_ne hzy hnone] at hz
    by_cases hze : z ∈ e.1
    · exact absurd (hK2 y e he hlt z hze hzy).1 (not_le.2 hz)
    · have : w z {e} = w z ∅ := by
        rw [← insert_empty_eq e]
        exact hirr z e ∅ hze
      rw [this] at hz
      exact absurd (hw z (empty_subset _)) (not_le.2 hz)
  · refine ⟨hya, z, ?_⟩
    rw [B_inner_ne hya hnone] at hz
    exact (hval z).trans_lt hz

-- After an outer step from a state with property (2), only agents envied before can be envied,
-- and `i` is not.
private theorem env_outer {own : Edge ι → Option ι} (h2 : P2 w own)
    {i : ι} (hlt : w i (B own i) < w i (U own i)) {y : ι} (hy : Env w (outer own i) y) :
    y ≠ i ∧ Env w own y := by
  have hval : ∀ z, w z (B own z) ≤ w z (B (outer own i) z) := fun z => by
    by_cases hz : z = i
    · subst hz
      rw [B_outer_self]
      exact hlt.le
    · rw [B_outer_ne hz]
  obtain ⟨z, hz⟩ := hy
  by_cases hyi : y = i
  · exfalso
    subst hyi
    rw [B_outer_self] at hz
    have hzy : z ≠ y := by
      rintro rfl
      rw [B_outer_self] at hz
      exact lt_irrefl _ hz
    rw [B_outer_ne hzy] at hz
    set e0 := edgeOf z y hzy
    have hat : ∀ g ∈ U own y, z ∈ g.1 → g = e0 := fun g hg hzg =>
      eq_edgeOf hzy hzg (mem_U.1 hg).2
    rw [w_eq_filter hirr hat] at hz
    by_cases he0 : e0 ∈ U own y
    · have hfil : (U own y).filter (· = e0) = {e0} := by
        ext g
        simp only [mem_filter, mem_singleton]
        constructor
        · exact fun h => h.2
        · rintro rfl
          exact ⟨he0, rfl⟩
      rw [hfil] at hz
      have := h2 z e0 (mem_U.2 ⟨(mem_U.1 he0).1, by simp [e0, edgeOf]⟩)
      exact absurd this (not_le.2 hz)
    · have hfil : (U own y).filter (· = e0) = ∅ := by
        ext g
        simp only [mem_filter, notMem_empty, iff_false, not_and]
        rintro hg rfl
        exact he0 hg
      rw [hfil] at hz
      exact absurd (hw z (empty_subset _)) (not_le.2 hz)
  · refine ⟨hyi, z, ?_⟩
    rw [B_outer_ne hyi] at hz
    exact (hval z).trans_lt hz

end Steps

end Core

end MathlibExt.GameTheory.FairDivision.EFXGraphicalValuations
