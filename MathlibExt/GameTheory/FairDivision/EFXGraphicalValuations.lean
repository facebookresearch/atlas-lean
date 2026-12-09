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
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith

/-!
# EFX allocations exist for graphical valuations

When the goods are the edges of a graph whose vertices are the agents, and each agent's monotone
valuation ignores the edges not incident to it, a complete EFX allocation exists
(`exists_isComplete_efx_of_graphical`), but there need not be one that gives every edge to one of
its endpoints (`exists_graphical_not_efx_orientation`).

## Main results

* `exists_isComplete_efx_of_graphical`: EFX allocations exist for graphical valuations.
* `exists_graphical_not_efx_orientation`: EFX orientations need not exist.

## Implementation notes

The proof follows §4 of Christodoulou, Fiat, Koutsoupias and Sgouritsa, with their algorithms
replaced by choices of maximal total value. Edges of value `0` complete the graph, so the goods
are the edges of the complete graph on the agents. With at most two agents there is at most one
edge, and any allocation is EFX. Otherwise:
* A single-edge orientation exists (orient a Hamiltonian cycle), and one of maximal total value
  plays the part of the output of the source's Algorithm 1 (`exists_initial`): it is EFX, every
  agent values its edge at least as much as each unallocated edge at it (property (2)), and
  following from any agent the other endpoint of its edge reaches an unenvied agent, since
  rotating the edges around a cycle of envied agents would raise the total value.
* If an envied agent prefers its unallocated edges to its bundle, one round of the source's
  Algorithm 2 (`outer`, then `inner`) gives a state with a special agent: an unenvied agent
  holding one edge whose other endpoint is unenvied (the source's Lemma 9). Otherwise, if an
  unallocated edge joins two envied agents with no agent safe for both, the source's Lemma 11
  gives such a state by moving edges along the chains of envied agents (`lemma11_cycle`,
  `lemma11_case1`, `lemma11_case2`).
* Among the EFX orientations with a special agent in which every violation of property (2) points
  at an unenvied agent that does not want the edge, one of maximal total value has properties (2)
  and (3), since the steps of Algorithm 2 raise the total value and stay in that class. The special
  agent is then safe for every envied agent (the source's Claim 10), which is property (4).
* Each remaining edge goes to an unenvied endpoint, or else to an agent safe for both endpoints
  (the source's Lemma 13).

For orientations, the instance is the source's Example 1, the complete graph on four agents with
two disjoint heavy edges and four light edges of weight `1`. The source takes the heavy weight
`v ≫ 1`; here it is `3`, and the argument needs only that it exceed `2`. In an EFX orientation,
the holder of a heavy edge holds nothing else, since the other endpoint holds at most its two light
edges; but the light edge between the two holders of the heavy edges must go to one of them.

## References

* G. Christodoulou, A. Fiat, E. Koutsoupias and A. Sgouritsa, *Envy-freeness up to any good
  allocations on graphs*, Mathematics of Operations Research (2026), doi:10.1287/moor.2025.0915;
  *Fair allocation in graphs*, EC 2023; numbering of the authors' version *EFX Allocations on
  Graphs* of 15 March 2025 (the version read): §3, Example 1; §4, Theorem 3. The source also shows
  that such an allocation can be computed in polynomial time, and that deciding whether an EFX
  orientation exists is NP-complete; neither is stated here.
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

omit [Fintype ι] in
private theorem w_union_irrel (i : ι) (R : Finset (Edge ι)) :
    ∀ T : Finset (Edge ι), (∀ e ∈ T, i ∉ e.1) → w i (R ∪ T) = w i R := by
  intro T
  induction T using Finset.induction_on with
  | empty => intro; simp
  | insert e T he ih =>
    intro hT
    rw [union_insert, hirr i e _ (hT e (mem_insert_self e T))]
    exact ih fun x hx => hT x (mem_insert_of_mem hx)

omit [Fintype ι] in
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

omit [Fintype ι] [DecidableEq ι] in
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

omit hw [Fintype ι] in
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
    · simp only [false_iff]
      rw [h]
      simpa using Ne.symm hya
    · rfl

omit hw hirr [Fintype ι] in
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
    · simp only [false_iff]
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

-- An inner step keeps the invariants and raises the total value.
private theorem inner_step {own : Edge ι → Option ι} (hor : IsOrient own) (hefx : IsEFX w own)
    (hK2 : K2 w own) {a : ι} {e : Edge ι} (he : e ∈ U own a) (hlt : w a (B own a) < w a {e}) :
    IsOrient (inner own a e) ∧ IsEFX w (inner own a e) ∧ K2 w (inner own a e) ∧
      Phi w own < Phi w (inner own a e) ∧ (Special w own → Special w (inner own a e)) := by
  obtain ⟨hnone, hae⟩ := mem_U.1 he
  have hval : ∀ z, w z (B own z) ≤ w z (B (inner own a e) z) := fun z => by
    by_cases hz : z = a
    · subst hz
      rw [B_inner_self]
      exact hlt.le
    · rw [B_inner_ne hz hnone]
  have henv := fun {y} (hy : Env w (inner own a e) y) => env_inner hw hirr hK2 he hlt hy
  refine ⟨fun g c hg => ?_, ?_, ?_, ?_, ?_⟩
  · simp only [inner] at hg
    by_cases h1 : g = e
    · simp only [h1, ↓reduceIte, Option.some.injEq] at hg
      subst hg
      exact h1 ▸ hae
    · simp only [h1, ↓reduceIte] at hg
      by_cases h2 : own g = some a
      · simp [h2] at hg
      · simp only [h2, ↓reduceIte] at hg
        exact hor g c hg
  · refine efx_of_single hw fun b hb g hg => ?_
    obtain ⟨hba, hb'⟩ := henv hb
    rw [B_inner_ne hba hnone] at hg ⊢
    obtain ⟨x, hxb, hB, -⟩ := env_single hw hirr hor hefx hb'
    rw [hB] at hg ⊢
    rw [mem_singleton.1 hg]
    simp
  · intro c f hf hltc x hx hxc
    obtain ⟨hf1, hcf⟩ := mem_U.1 hf
    obtain ⟨-, hf2⟩ := inner_eq_none.1 hf1
    rcases hf2 with hfn | hfa
    · obtain ⟨h1, h2⟩ := hK2 c f (mem_U.2 ⟨hfn, hcf⟩) ((hval c).trans_lt hltc) x hx hxc
      exact ⟨h1.trans (hval x), fun h => h2 (henv h).2⟩
    · have haf : a ∈ f.1 := hor f a hfa
      have hfB : w a {f} ≤ w a (B own a) := hw a (singleton_subset_iff.2 (mem_B.2 hfa))
      by_cases hca : c = a
      · subst hca
        rw [B_inner_self] at hltc
        linarith
      · have hxa : x = a := by
          have := eq_edgeOf hca hcf haf
          rw [this] at hx
          simp only [edgeOf, Sym2.mem_iff] at hx
          exact hx.resolve_left hxc
        subst hxa
        refine ⟨?_, fun h => (henv h).1 rfl⟩
        rw [B_inner_self]
        linarith
  · exact Finset.sum_lt_sum (fun z _ => hval z) ⟨a, mem_univ _, by rw [B_inner_self]; exact hlt⟩
  · rintro ⟨k, g, hkg, hk, hg⟩
    by_cases hka : k = a
    · refine ⟨a, e, B_inner_self own a e, fun h => (henv h).1 rfl, fun x hx h => ?_⟩
      obtain ⟨hxa, hx'⟩ := henv h
      exact (hK2 a e he hlt x hx hxa).2 hx'
    · exact ⟨k, g, by rw [B_inner_ne hka hnone]; exact hkg, fun h => hk (henv h).2,
        fun x hx h => hg x hx (henv h).2⟩

-- An outer step from a state with property (2) keeps the invariants and raises the total value.
private theorem outer_step {own : Edge ι → Option ι} (hor : IsOrient own) (hefx : IsEFX w own)
    (h2 : P2 w own) {i : ι} (hi : Env w own i) (hlt : w i (B own i) < w i (U own i)) :
    IsOrient (outer own i) ∧ IsEFX w (outer own i) ∧ K2 w (outer own i) ∧
      Phi w own < Phi w (outer own i) ∧ (Special w own → Special w (outer own i)) := by
  have hval : ∀ z, w z (B own z) ≤ w z (B (outer own i) z) := fun z => by
    by_cases hz : z = i
    · subst hz
      rw [B_outer_self]
      exact hlt.le
    · rw [B_outer_ne hz]
  have henv := fun {y} (hy : Env w (outer own i) y) => env_outer hw hirr h2 hlt hy
  refine ⟨fun g c hg => ?_, ?_, ?_, ?_, ?_⟩
  · simp only [outer] at hg
    by_cases h1 : g ∈ U own i
    · simp only [h1, ↓reduceIte, Option.some.injEq] at hg
      subst hg
      exact (mem_U.1 h1).2
    · simp only [h1, ↓reduceIte] at hg
      by_cases h3 : own g = some i
      · simp [h3] at hg
      · simp only [h3, ↓reduceIte] at hg
        exact hor g c hg
  · refine efx_of_single hw fun b hb g hg => ?_
    obtain ⟨hbi, hb'⟩ := henv hb
    rw [B_outer_ne hbi] at hg ⊢
    obtain ⟨x, hxb, hB, -⟩ := env_single hw hirr hor hefx hb'
    rw [hB] at hg ⊢
    rw [mem_singleton.1 hg]
    simp
  · intro c f hf hltc x hx hxc
    obtain ⟨hf1, hcf⟩ := mem_U.1 hf
    obtain ⟨-, hf2⟩ := outer_eq_none.1 hf1
    rcases hf2 with hfn | hfi
    · exact absurd ((h2 c f (mem_U.2 ⟨hfn, hcf⟩)).trans (hval c)) (not_le.2 hltc)
    · have hif : i ∈ f.1 := hor f i hfi
      have hfB : w i {f} ≤ w i (B own i) := hw i (singleton_subset_iff.2 (mem_B.2 hfi))
      by_cases hci : c = i
      · subst hci
        rw [B_outer_self] at hltc
        linarith
      · have hxi : x = i := by
          have := eq_edgeOf hci hcf hif
          rw [this] at hx
          simp only [edgeOf, Sym2.mem_iff] at hx
          exact hx.resolve_left hxc
        subst hxi
        refine ⟨?_, fun h => (henv h).1 rfl⟩
        rw [B_outer_self]
        linarith
  · exact Finset.sum_lt_sum (fun z _ => hval z) ⟨i, mem_univ _, by rw [B_outer_self]; exact hlt⟩
  · rintro ⟨k, g, hkg, hk, hg⟩
    have hki : k ≠ i := by
      rintro rfl
      exact hk hi
    exact ⟨k, g, by rw [B_outer_ne hki]; exact hkg, fun h => hk (henv h).2,
      fun x hx h => hg x hx (henv h).2⟩

omit hw in
-- The source's Claim 10: with properties (1)–(3), the special agent is safe for every envied
-- agent, so property (4) holds.
private theorem p4_of_special {own : Edge ι → Option ι} (h3 : P3 w own)
    (hsp : Special w own) : P4 w own := by
  obtain ⟨k, g, hkg, hk, hg⟩ := hsp
  intro f _ hall
  refine ⟨k, fun x hx => ⟨hk, ?_⟩⟩
  have hxe := hall x hx
  have hxg : x ∉ g.1 := fun h => hg x h hxe
  calc w x (B own k ∪ U own x) = w x (U own x) := by
        refine w_congr hirr x fun e hex => ?_
        rw [hkg, mem_union, mem_singleton]
        constructor
        · rintro (rfl | h)
          · exact absurd hex hxg
          · exact h
        · exact Or.inr
    _ ≤ w x (B own x) := h3 x hxe

-- From a state with the invariants and a special agent, a state of maximal total value among
-- them has properties (1), (2) and (4).
private theorem exists_final {own0 : Edge ι → Option ι} (hor : IsOrient own0)
    (hefx : IsEFX w own0) (hK2 : K2 w own0) (hsp : Special w own0) :
    ∃ own, IsOrient own ∧ IsEFX w own ∧ P2 w own ∧ P4 w own := by
  classical
  let S : Finset (Edge ι → Option ι) :=
    univ.filter fun own => IsOrient own ∧ IsEFX w own ∧ K2 w own ∧ Special w own
  obtain ⟨own, hmem, hmax⟩ := exists_max_image S (Phi w)
    ⟨own0, mem_filter.2 ⟨mem_univ _, hor, hefx, hK2, hsp⟩⟩
  obtain ⟨-, hor', hefx', hK2', hsp'⟩ := mem_filter.1 hmem
  have h2 : P2 w own := by
    by_contra h
    simp only [P2, not_forall, not_le] at h
    obtain ⟨a, e, he, hlt⟩ := h
    obtain ⟨h1, h2, h3, h4, h5⟩ := inner_step hw hirr hor' hefx' hK2' he hlt
    exact absurd (hmax _ (mem_filter.2 ⟨mem_univ _, h1, h2, h3, h5 hsp'⟩)) (not_le.2 h4)
  have h3 : P3 w own := by
    by_contra h
    simp only [P3, not_forall, not_le] at h
    obtain ⟨i, hi, hlt⟩ := h
    obtain ⟨h1, h2', h3, h4, h5⟩ := outer_step hw hirr hor' hefx' h2 hi hlt
    exact absurd (hmax _ (mem_filter.2 ⟨mem_univ _, h1, h2', h3, h5 hsp'⟩)) (not_le.2 h4)
  exact ⟨own, hor', hefx', h2, p4_of_special hirr h3 hsp'⟩

-- The source's Lemma 9: from an EFX orientation with property (2) but not (3), one round of
-- Algorithm 2 reaches a state with the invariants and a special agent.
private theorem special_of_not_p3 {own : Edge ι → Option ι} (hor : IsOrient own)
    (hefx : IsEFX w own) (h2 : P2 w own) (h3 : ¬ P3 w own) :
    ∃ own', IsOrient own' ∧ IsEFX w own' ∧ K2 w own' ∧ Special w own' := by
  simp only [P3, not_forall, not_le] at h3
  obtain ⟨i, hi, hlt⟩ := h3
  obtain ⟨hor1, hefx1, hK21, -, -⟩ := outer_step hw hirr hor hefx h2 hi hlt
  obtain ⟨m, hmi, hB, hm⟩ := env_single hw hirr hor hefx hi
  set f := edgeOf m i hmi
  have hfi : own f = some i := mem_B.1 (by rw [hB]; exact mem_singleton_self f)
  have hfU : f ∈ U (outer own i) m := by
    refine mem_U.2 ⟨outer_eq_none.2 ⟨fun h => ?_, Or.inr hfi⟩, by simp [f, edgeOf]⟩
    rw [(mem_U.1 h).1] at hfi
    cases hfi
  have hlt' : w m (B (outer own i) m) < w m {f} := by
    rw [B_outer_ne hmi]
    exact hm
  obtain ⟨hor2, hefx2, hK22, -, -⟩ := inner_step hw hirr hor1 hefx1 hK21 hfU hlt'
  refine ⟨_, hor2, hefx2, hK22, m, f, B_inner_self _ m f,
    fun h => (env_inner hw hirr hK21 hfU hlt' h).1 rfl, fun x hx h => ?_⟩
  obtain ⟨hxm, hx'⟩ := env_inner hw hirr hK21 hfU hlt' h
  have hxi : x = i := by
    simp only [f, edgeOf, Sym2.mem_iff] at hx
    exact hx.resolve_left hxm
  subst hxi
  exact (env_outer hw hirr h2 hlt hx').1 rfl

end Steps

/-! ### The initial orientation -/

section Single

-- The orientation in which agent `a` holds exactly the edge `E a`.
open scoped Classical in
private noncomputable def ownOf (E : ι → Edge ι) : Edge ι → Option ι := fun g =>
  if h : ∃ a, E a = g then some (Classical.choose h) else none

private theorem ownOf_E {E : ι → Edge ι} (hE : Function.Injective E) (a : ι) :
    ownOf E (E a) = some a := by
  have h : ∃ b, E b = E a := ⟨a, rfl⟩
  simp only [ownOf, h, ↓reduceDIte]
  exact congrArg some (hE (Classical.choose_spec h))

private theorem ownOf_eq_none {E : ι → Edge ι} {g : Edge ι} :
    ownOf E g = none ↔ ∀ a, E a ≠ g := by
  simp only [ownOf]
  split_ifs with h
  · simp only [false_iff, not_forall, not_not]
    exact h
  · push Not at h
    simp [h]

private theorem B_ownOf {E : ι → Edge ι} (hE : Function.Injective E) (a : ι) :
    B (ownOf E) a = {E a} := by
  ext g
  rw [mem_B, mem_singleton]
  constructor
  · intro h
    by_cases hg : ∃ b, E b = g
    · obtain ⟨b, rfl⟩ := hg
      rw [ownOf_E hE] at h
      cases h
      rfl
    · push Not at hg
      rw [ownOf_eq_none.2 hg] at h
      cases h
  · rintro rfl
    exact ownOf_E hE a

private theorem orient_ownOf {E : ι → Edge ι} (hE : Function.Injective E)
    (hmem : ∀ a, a ∈ (E a).1) : IsOrient (ownOf E) := fun g a h => by
  by_cases hg : ∃ b, E b = g
  · obtain ⟨b, rfl⟩ := hg
    rw [ownOf_E hE] at h
    cases h
    exact hmem _
  · push Not at hg
    rw [ownOf_eq_none.2 hg] at h
    cases h

variable (hw : ∀ i, Monotone (w i)) (hirr : ∀ i (e : Edge ι) S, i ∉ e.1 → w i (insert e S) = w i S)
include hw

omit hirr in
private theorem efx_ownOf {E : ι → Edge ι} (hE : Function.Injective E) : IsEFX w (ownOf E) :=
  efx_of_single hw fun b _ g hg => by
    rw [B_ownOf hE] at hg ⊢
    rw [mem_singleton.1 hg]
    simp

include hirr

-- In a single-edge orientation, an envied agent `c` is envied by the other endpoint `f c` of its
-- edge.
private theorem env_ownOf {E : ι → Edge ι} (hE : Function.Injective E) (hmem : ∀ a, a ∈ (E a).1)
    {f : ι → ι} (hf : ∀ a, f a ∈ (E a).1 ∧ f a ≠ a) {c : ι} (hc : Env w (ownOf E) c) :
    w (f c) {E (f c)} < w (f c) {E c} := by
  obtain ⟨x, hxc, hB, hlt⟩ := env_single hw hirr (orient_ownOf hE hmem) (efx_ownOf hw hE) hc
  rw [B_ownOf hE] at hB
  have hEc : E c = edgeOf x c hxc := singleton_injective hB
  have hx : x = f c := by
    have h1 : f c ∈ s(x, c) := by
      have := (hf c).1
      rw [hEc] at this
      simpa [edgeOf] using this
    rcases Sym2.mem_iff.1 h1 with h | h
    · exact h.symm
    · exact absurd h (hf c).2
  subst hx
  rw [B_ownOf hE, ← hEc] at hlt
  exact hlt

-- A single-edge orientation exists when there are at least three agents: orient a Hamiltonian
-- cycle.
omit hw hirr [DecidableEq ι] in
private theorem exists_single_orient (hcard : 3 ≤ Fintype.card ι) :
    ∃ E : ι → Edge ι, (∀ a, a ∈ (E a).1) ∧ Function.Injective E := by
  classical
  set n := Fintype.card ι
  let σ := Fintype.equivFin ι
  let nxt : ι → ι := fun a =>
    if h : (σ a : ℕ) + 1 < n then σ.symm ⟨(σ a : ℕ) + 1, h⟩ else σ.symm ⟨0, by omega⟩
  have hσ : ∀ a, (σ (nxt a) : ℕ) = if (σ a : ℕ) + 1 < n then (σ a : ℕ) + 1 else 0 := fun a => by
    simp only [nxt]
    split_ifs <;> simp
  have hne : ∀ a, a ≠ nxt a := fun a h => by
    have := hσ a
    rw [← h] at this
    split_ifs at this <;> omega
  refine ⟨fun a => edgeOf a (nxt a) (hne a), fun a => by simp [edgeOf], fun a b hab => ?_⟩
  simp only [edgeOf, Subtype.mk.injEq, Sym2.eq_iff] at hab
  rcases hab with ⟨h, -⟩ | ⟨h1, h2⟩
  · exact h
  · exfalso
    have e1 := congrArg (fun x => (σ x : ℕ)) h1
    have e2 := congrArg (fun x => (σ x : ℕ)) h2
    rw [hσ] at e1 e2
    have ha := (σ a).2
    have hb := (σ b).2
    split_ifs at e1 e2 <;> omega

private def PhiE (E : ι → Edge ι) : ℝ := ∑ a, w a {E a}

-- A single-edge orientation of maximal total value has property (2), and following the other
-- endpoints of the edges from any agent reaches an unenvied agent.
private theorem exists_initial (hcard : 3 ≤ Fintype.card ι) :
    ∃ E : ι → Edge ι, (∀ a, a ∈ (E a).1) ∧ Function.Injective E ∧ P2 w (ownOf E) ∧
      ∀ f : ι → ι, (∀ a, f a ∈ (E a).1 ∧ f a ≠ a) → ∀ b, ∃ t, ¬ Env w (ownOf E) (f^[t] b) := by
  classical
  let S : Finset (ι → Edge ι) := univ.filter fun E => (∀ a, a ∈ (E a).1) ∧ Function.Injective E
  obtain ⟨E0, hE0, hE0'⟩ := exists_single_orient (ι := ι) hcard
  obtain ⟨E, hmemS, hmax⟩ := exists_max_image S (PhiE (w := w))
    ⟨E0, mem_filter.2 ⟨mem_univ _, hE0, hE0'⟩⟩
  obtain ⟨-, hmem, hE⟩ := mem_filter.1 hmemS
  refine ⟨E, hmem, hE, ?_, ?_⟩
  · intro a e he
    by_contra hlt
    push Not at hlt
    obtain ⟨hnone, hae⟩ := mem_U.1 he
    have hfree := ownOf_eq_none.1 hnone
    rw [B_ownOf hE] at hlt
    let E' := Function.update E a e
    have hE'a : E' a = e := by simp [E']
    have hE'x : ∀ x, x ≠ a → E' x = E x := fun x hx => by simp [E', hx]
    have hmem' : ∀ x, x ∈ (E' x).1 := fun x => by
      by_cases hx : x = a
      · subst hx
        rw [hE'a]
        exact hae
      · rw [hE'x x hx]
        exact hmem x
    have hinj' : Function.Injective E' := fun x y hxy => by
      by_cases hx : x = a <;> by_cases hy : y = a
      · rw [hx, hy]
      · subst hx
        rw [hE'a, hE'x y hy] at hxy
        exact absurd hxy.symm (hfree y)
      · subst hy
        rw [hE'a, hE'x x hx] at hxy
        exact absurd hxy (hfree x)
      · rw [hE'x x hx, hE'x y hy] at hxy
        exact hE hxy
    have hlt' : PhiE (w := w) E < PhiE (w := w) E' := by
      refine Finset.sum_lt_sum (fun x _ => ?_) ⟨a, mem_univ _, by rw [hE'a]; exact hlt⟩
      by_cases hx : x = a
      · subst hx
        rw [hE'a]
        exact hlt.le
      · rw [hE'x x hx]
    exact absurd (hmax E' (mem_filter.2 ⟨mem_univ _, hmem', hinj'⟩)) (not_le.2 hlt')
  · intro f hf b
    by_contra hall
    push Not at hall
    obtain ⟨s₁, s₂, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite fun t => f^[t] b
    -- A cycle of envied agents.
    obtain ⟨c0, m, hm, hper, henvP⟩ : ∃ c0 m, 0 < m ∧ f^[m] c0 = c0 ∧
        ∀ t, Env w (ownOf E) (f^[t] c0) := by
      rcases lt_or_gt_of_ne hne with h | h
      · refine ⟨f^[s₁] b, s₂ - s₁, by omega, ?_, fun t => ?_⟩
        · rw [← Function.iterate_add_apply, Nat.sub_add_cancel h.le]
          exact heq.symm
        · rw [← Function.iterate_add_apply]
          exact hall _
      · refine ⟨f^[s₂] b, s₁ - s₂, by omega, ?_, fun t => ?_⟩
        · rw [← Function.iterate_add_apply, Nat.sub_add_cancel h.le]
          exact heq
        · rw [← Function.iterate_add_apply]
          exact hall _
    let P : Finset ι := univ.filter fun c => ∃ t, f^[t] c0 = c
    have hPenv : ∀ c ∈ P, Env w (ownOf E) c := fun c hc => by
      obtain ⟨t, rfl⟩ := (mem_filter.1 hc).2
      exact henvP t
    have hmaps : ∀ c ∈ P, f c ∈ P := fun c hc => by
      obtain ⟨t, rfl⟩ := (mem_filter.1 hc).2
      exact mem_filter.2 ⟨mem_univ _, t + 1, Function.iterate_succ_apply' f t c0⟩
    have hsurj : ∀ c ∈ P, ∃ d, ∃ _ : d ∈ P, f d = c := fun c hc => by
      obtain ⟨t, rfl⟩ := (mem_filter.1 hc).2
      refine ⟨f^[t + m - 1] c0, mem_filter.2 ⟨mem_univ _, _, rfl⟩, ?_⟩
      rw [← Function.iterate_succ_apply' f, show (t + m - 1).succ = t + m by omega,
        Function.iterate_add_apply, hper]
    have hinjP : ∀ c ∈ P, ∀ d ∈ P, f c = f d → c = d := fun c hc d hd h =>
      inj_on_of_surj_on_of_card_le (fun x _ => f x) (fun x hx => hmaps x hx) hsurj le_rfl
        hc hd h
    let E' : ι → Edge ι := fun y => if h : ∃ c ∈ P, f c = y then E (Classical.choose h) else E y
    have hE'p : ∀ y (h : ∃ c ∈ P, f c = y), E' y = E (Classical.choose h) := fun y h => by
      simp only [E', h, ↓reduceDIte]
    have hE'n : ∀ y, (¬ ∃ c ∈ P, f c = y) → E' y = E y := fun y h => by
      simp only [E', h, ↓reduceDIte]
    have hmem' : ∀ y, y ∈ (E' y).1 := fun y => by
      by_cases h : ∃ c ∈ P, f c = y
      · rw [hE'p y h]
        have := (hf (Classical.choose h)).1
        rwa [(Classical.choose_spec h).2] at this
      · rw [hE'n y h]
        exact hmem y
    have hinj' : Function.Injective E' := fun y y' hyy => by
      by_cases h : ∃ c ∈ P, f c = y <;> by_cases h' : ∃ c ∈ P, f c = y'
      · rw [hE'p y h, hE'p y' h'] at hyy
        rw [← (Classical.choose_spec h).2, ← (Classical.choose_spec h').2, hE hyy]
      · rw [hE'p y h, hE'n y' h'] at hyy
        have := hE hyy
        exfalso
        apply h'
        obtain ⟨d, hd, hfd⟩ := hsurj y' (this ▸ (Classical.choose_spec h).1)
        exact ⟨d, hd, hfd⟩
      · rw [hE'n y h, hE'p y' h'] at hyy
        have := hE hyy
        exfalso
        apply h
        obtain ⟨d, hd, hfd⟩ := hsurj y (this ▸ (Classical.choose_spec h').1)
        exact ⟨d, hd, hfd⟩
      · rw [hE'n y h, hE'n y' h'] at hyy
        exact hE hyy
    have hgain : ∀ y (h : ∃ c ∈ P, f c = y), w y {E y} < w y {E (Classical.choose h)} :=
      fun y h => by
        have hc := Classical.choose_spec h
        have := env_ownOf hw hirr hE hmem hf (hPenv _ hc.1)
        rwa [hc.2] at this
    have hc0 : ∃ c ∈ P, f c = c0 := by
      obtain ⟨d, hd, hfd⟩ := hsurj c0 (mem_filter.2 ⟨mem_univ _, 0, rfl⟩)
      exact ⟨d, hd, hfd⟩
    have hlt' : PhiE (w := w) E < PhiE (w := w) E' := by
      refine Finset.sum_lt_sum (fun y _ => ?_)
        ⟨c0, mem_univ _, by rw [hE'p c0 hc0]; exact hgain c0 hc0⟩
      by_cases h : ∃ c ∈ P, f c = y
      · rw [hE'p y h]
        exact (hgain y h).le
      · rw [hE'n y h]
    exact absurd (hmax E' (mem_filter.2 ⟨mem_univ _, hmem', hinj'⟩)) (not_le.2 hlt')

end Single

/-! ### Chains of envied agents (the source's Lemma 11) -/

section Chains

variable (hw : ∀ i, Monotone (w i)) (hirr : ∀ i (e : Edge ι) S, i ∉ e.1 → w i (insert e S) = w i S)

-- Along a chain `a, f a, f (f a), …` whose first `q` agents are envied and whose `q`-th is not,
-- the first `q + 1` agents are distinct.
omit [Fintype ι] [DecidableEq ι] in
private theorem chain_inj {P : ι → Prop} {f : ι → ι} {a : ι} {q : ℕ}
    (henv : ∀ t < q, P (f^[t] a)) (hq : ¬ P (f^[q] a)) :
    ∀ t₁ ≤ q, ∀ t₂ ≤ q, f^[t₁] a = f^[t₂] a → t₁ = t₂ := by
  have key : ∀ t₁ t₂, t₁ < t₂ → t₂ ≤ q → f^[t₁] a ≠ f^[t₂] a := by
    intro t₁ t₂ h12 h2q heq
    have hshift : ∀ k, f^[t₁ + k] a = f^[t₂ + k] a := fun k => by
      rw [Nat.add_comm t₁, Nat.add_comm t₂, Function.iterate_add_apply,
        Function.iterate_add_apply, heq]
    have := hshift (q - t₂)
    rw [show t₂ + (q - t₂) = q by omega] at this
    exact hq (this ▸ henv _ (by omega))
  intro t₁ h1 t₂ h2 heq
  rcases lt_trichotomy t₁ t₂ with h | h | h
  · exact absurd heq (key t₁ t₂ h h2)
  · exact h
  · exact absurd heq.symm (key t₂ t₁ h h1)

-- `E` with the edge of `f^[t] a` moved to the next agent `f^[t + 1] a`, for each `t < q`.
open scoped Classical in
private noncomputable def shiftE (E : ι → Edge ι) (f : ι → ι) (a : ι) (q : ℕ) : ι → Edge ι :=
  fun y => if h : ∃ t < q, f^[t + 1] a = y then E (f^[Nat.find h] a) else E y

omit [Fintype ι] in
private theorem shiftE_apply {P : ι → Prop} {E : ι → Edge ι} {f : ι → ι} {a : ι} {q : ℕ}
    (henv : ∀ t < q, P (f^[t] a)) (hq : ¬ P (f^[q] a)) {t : ℕ} (ht : t < q) :
    shiftE E f a q (f^[t + 1] a) = E (f^[t] a) := by
  classical
  have h : ∃ t' < q, f^[t' + 1] a = f^[t + 1] a := ⟨t, ht, rfl⟩
  simp only [shiftE, h, ↓reduceDIte]
  have hs := Nat.find_spec h
  have := chain_inj henv hq _ (by omega) _ (by omega) hs.2
  rw [show Nat.find h = t by omega]

omit [Fintype ι] in
private theorem shiftE_of_not {E : ι → Edge ι} {f : ι → ι} {a : ι} {q : ℕ} {y : ι}
    (hy : ∀ t < q, f^[t + 1] a ≠ y) : shiftE E f a q y = E y := by
  classical
  have h : ¬ ∃ t < q, f^[t + 1] a = y := fun ⟨t, ht, h⟩ => hy t ht h
  simp only [shiftE, h, ↓reduceDIte]

omit [Fintype ι] [DecidableEq ι] in
-- Two chains whose ends point at different agents are disjoint.
private theorem chains_disjoint {P : ι → Prop} {f : ι → ι} {i j : ι} {q p : ℕ}
    (henvi : ∀ t < q, P (f^[t] i)) (hqi : ¬ P (f^[q] i))
    (henvj : ∀ t < p, P (f^[t] j)) (hpj : ¬ P (f^[p] j)) (hne : f (f^[q] i) ≠ f (f^[p] j)) :
    ∀ t ≤ q, ∀ u ≤ p, f^[t] i ≠ f^[u] j := by
  intro t ht u hu heq
  have hk : ∀ k, f^[t + k] i = f^[u + k] j := fun k => by
    rw [Nat.add_comm t, Nat.add_comm u, Function.iterate_add_apply, Function.iterate_add_apply,
      heq]
  have h1 : p - u ≤ q - t := by
    by_contra hlt
    have := henvj (u + (q - t)) (by omega)
    rw [← hk, show t + (q - t) = q by omega] at this
    exact hqi this
  have h2 : q - t ≤ p - u := by
    by_contra hlt
    have := henvi (t + (p - u)) (by omega)
    rw [hk, show u + (p - u) = p by omega] at this
    exact hpj this
  apply hne
  have := hk (q - t)
  rw [show t + (q - t) = q by omega, show u + (q - t) = p by omega] at this
  rw [this]

end Chains

section Lemma11

variable (hw : ∀ i, Monotone (w i)) (hirr : ∀ i (e : Edge ι) S, i ∉ e.1 → w i (insert e S) = w i S)
variable {E : ι → Edge ι} (hmem : ∀ a, a ∈ (E a).1) (hE : Function.Injective E) {f : ι → ι}
  (hf : ∀ a, f a ∈ (E a).1 ∧ f a ≠ a)

omit [Fintype ι] [DecidableEq ι] in
include hmem hf in
private theorem E_eq (a : ι) : E a = edgeOf a (f a) (hf a).2.symm :=
  eq_edgeOf _ (hmem a) (hf a).1

omit [Fintype ι] [DecidableEq ι] in
include hmem hf in
-- The endpoints of `E a` are `a` and `f a`.
private theorem mem_E {a x : ι} (hx : x ∈ (E a).1) : x = a ∨ x = f a := by
  rw [E_eq hmem hf a] at hx
  simpa [edgeOf] using Sym2.mem_iff.1 hx

include hw hirr

-- In a single-edge orientation, an agent is unenvied when the other endpoint of its edge does not
-- prefer that edge.
private theorem not_env_ownOf {E' : ι → Edge ι} (hE' : Function.Injective E') {y : ι}
    (h : ∀ z ∈ (E' y).1, z ≠ y → w z {E' y} ≤ w z {E' z}) : ¬ Env w (ownOf E') y := by
  rintro ⟨z, hz⟩
  rw [B_ownOf hE', B_ownOf hE'] at hz
  by_cases hzy : z = y
  · subst hzy
    exact lt_irrefl _ hz
  by_cases hze : z ∈ (E' y).1
  · exact absurd (h z hze hzy) (not_le.2 hz)
  · have : w z {E' y} = w z ∅ := by
      rw [← insert_empty_eq (E' y)]
      exact hirr z _ ∅ hze
    rw [this] at hz
    exact absurd (hw z (empty_subset _)) (not_le.2 hz)

include hmem hE hf

-- The source's Lemma 11, second scenario, Case 1: `i`'s chain ends at `r` holding the edge to
-- `j`, `j`'s chain ends at `s` holding the edge to `i`, and `i` weakly prefers the edge to `j`
-- over the edge to `s`. Shift `i`'s chain and give `i` its best unallocated edge.
private theorem lemma11_case1 (h2 : P2 w (ownOf E)) {i j : ι} (hij : i ≠ j)
    (hi : Env w (ownOf E) i) (hU : edgeOf i j hij ∈ U (ownOf E) i) {q p : ℕ}
    (henvi : ∀ t < q, Env w (ownOf E) (f^[t] i)) (hqi : ¬ Env w (ownOf E) (f^[q] i))
    (henvj : ∀ t < p, Env w (ownOf E) (f^[t] j)) (hpj : ¬ Env w (ownOf E) (f^[p] j))
    (hr : f (f^[q] i) = j) (hs : f (f^[p] j) = i)
    (hcase : w i {E (f^[p] j)} ≤ w i {edgeOf i j hij}) :
    ∃ own', IsOrient own' ∧ IsEFX w own' ∧ K2 w own' ∧ Special w own' := by
  classical
  set own := ownOf E
  have hq1 : 1 ≤ q := by
    by_contra h
    have : q = 0 := by omega
    subst this
    exact hqi hi
  have hinj := chain_inj henvi hqi
  have hinjj := chain_inj henvj hpj
  set r := f^[q] i with hr_def
  set s := f^[p] j with hs_def
  -- `j` and `s` are off `i`'s chain.
  have hj_off : ∀ t < q, f^[t + 1] i ≠ j := by
    intro t ht hjt
    have hk : ∀ k, f^[k] j = f^[t + 1 + k] i := fun k => by
      rw [← hjt, ← Function.iterate_add_apply, Nat.add_comm k]
    have hp_le : p ≤ q - t - 1 := by
      by_contra hlt
      have := henvj (q - t - 1) (by omega)
      rw [hk, show t + 1 + (q - t - 1) = q by omega] at this
      exact hqi this
    have hge : q ≤ t + 1 + p := by
      by_contra hlt
      have := henvi (t + 1 + p) (by omega)
      rw [← hk] at this
      exact hpj this
    have hsr : s = r := by
      rw [hs_def, hk, show t + 1 + p = q by omega]
    have := hs
    rw [hsr, hr] at this
    exact hij this.symm
  have hji : j ≠ i := Ne.symm hij
  have hs_off : ∀ t < q, f^[t + 1] i ≠ s := by
    intro t ht hst
    have ht1 : t + 1 = q := by
      by_contra hne
      exact hpj (hst ▸ henvi (t + 1) (by omega))
    have hsr : s = r := by rw [← hst, ht1]
    have := hs
    rw [hsr, hr] at this
    exact hij this.symm
  have hsi : s ≠ i := fun h => hpj (h ▸ hi)
  have hne_i : ∀ t < q, f^[t + 1] i ≠ i := fun t ht h =>
    absurd (hinj (t + 1) (by omega) 0 (by omega) h) (by omega)
  -- `i`'s best unallocated edge.
  obtain ⟨g, hgU, hgmax⟩ := exists_max_image (U own i) (fun g => w i {g}) ⟨_, hU⟩
  obtain ⟨hgnone, hig⟩ := mem_U.1 hgU
  have hgfree := ownOf_eq_none.1 hgnone
  set E' := Function.update (shiftE E f i q) i g with hE'_def
  have hE'i : E' i = g := by simp [hE'_def]
  have hE'c : ∀ t < q, E' (f^[t + 1] i) = E (f^[t] i) := fun t ht => by
    rw [hE'_def, Function.update_of_ne (hne_i t ht), shiftE_apply henvi hqi ht]
  have hE'o : ∀ y, y ≠ i → (∀ t < q, f^[t + 1] i ≠ y) → E' y = E y := fun y hyi hy => by
    rw [hE'_def, Function.update_of_ne hyi, shiftE_of_not hy]
  -- Every agent but `i` weakly gains.
  have hgain : ∀ t < q, w (f^[t + 1] i) {E (f^[t + 1] i)} < w (f^[t + 1] i) {E (f^[t] i)} :=
    fun t ht => by
      have := env_ownOf hw hirr hE hmem hf (henvi t ht)
      rwa [← Function.iterate_succ_apply' f t i] at this
  have hval : ∀ x, x ≠ i → w x {E x} ≤ w x {E' x} := fun x hxi => by
    by_cases hx : ∃ t < q, f^[t + 1] i = x
    · obtain ⟨t, ht, rfl⟩ := hx
      rw [hE'c t ht]
      exact (hgain t ht).le
    · push Not at hx
      rw [hE'o x hxi hx]
  have hmem' : ∀ y, y ∈ (E' y).1 := fun y => by
    by_cases hyi : y = i
    · subst hyi
      rw [hE'i]
      exact hig
    by_cases hy : ∃ t < q, f^[t + 1] i = y
    · obtain ⟨t, ht, rfl⟩ := hy
      rw [hE'c t ht, Function.iterate_succ_apply']
      exact (hf _).1
    · push Not at hy
      rw [hE'o y hyi hy]
      exact hmem y
  -- The edges `E'` assigns: `g`, the edges of the chain before `r`, and the others' own edges.
  have hcases : ∀ y, (y = i ∧ E' y = g) ∨ (∃ t < q, f^[t + 1] i = y ∧ E' y = E (f^[t] i)) ∨
      (y ≠ i ∧ (∀ t < q, f^[t + 1] i ≠ y) ∧ E' y = E y) := fun y => by
    by_cases hyi : y = i
    · exact Or.inl ⟨hyi, hyi ▸ hE'i⟩
    by_cases hy : ∃ t < q, f^[t + 1] i = y
    · obtain ⟨t, ht, rfl⟩ := hy
      exact Or.inr (Or.inl ⟨t, ht, rfl, hE'c t ht⟩)
    · push Not at hy
      exact Or.inr (Or.inr ⟨hyi, hy, hE'o y hyi hy⟩)
  have hinj' : Function.Injective E' := by
    intro y z hyz
    rcases hcases y with ⟨rfl, hy⟩ | ⟨t, ht, rfl, hy⟩ | ⟨hyi, hy1, hy⟩ <;>
      rcases hcases z with ⟨rfl, hz⟩ | ⟨u, hu, rfl, hz⟩ | ⟨hzi, hz1, hz⟩
    · rfl
    · rw [hy, hz] at hyz
      exact absurd hyz.symm (hgfree _)
    · rw [hy, hz] at hyz
      exact absurd hyz.symm (hgfree _)
    · rw [hy, hz] at hyz
      exact absurd hyz (hgfree _)
    · rw [hy, hz] at hyz
      rw [hinj t (by omega) u (by omega) (hE hyz)]
    · rw [hy, hz] at hyz
      have h1 := hE hyz
      exfalso
      rcases Nat.eq_zero_or_pos t with h0 | hpos
      · subst h0
        exact hzi h1.symm
      · exact hz1 (t - 1) (by omega) (by rw [show t - 1 + 1 = t by omega]; exact h1)
    · rw [hy, hz] at hyz
      exact absurd hyz (hgfree _)
    · rw [hy, hz] at hyz
      have h1 := hE hyz
      exfalso
      rcases Nat.eq_zero_or_pos u with h0 | hpos
      · subst h0
        exact hyi h1
      · exact hy1 (u - 1) (by omega) (by rw [show u - 1 + 1 = u by omega]; exact h1.symm)
    · rw [hy, hz] at hyz
      exact hE hyz
  have hor' := orient_ownOf hinj' hmem'
  have hefx' := efx_ownOf hw hinj'
  -- Property (2).
  have h2' : P2 w (ownOf E') := by
    intro x e he
    obtain ⟨henone, hxe⟩ := mem_U.1 he
    have hefree := ownOf_eq_none.1 henone
    rw [B_ownOf hinj']
    by_cases heE : ∃ y, E y = e
    · obtain ⟨y, rfl⟩ := heE
      -- The only edge of `E` that `E'` does not assign is `E r`.
      have hyr : y = r := by
        by_contra hyr
        by_cases hy : ∃ t < q, f^[t] i = y
        · obtain ⟨t, ht, rfl⟩ := hy
          exact hefree _ (hE'c t ht)
        · push Not at hy
          have hyi : y ≠ i := fun h => hy 0 (by omega) h.symm
          have hy1 : ∀ t < q, f^[t + 1] i ≠ y := fun t ht h => by
            rcases Nat.lt_or_ge (t + 1) q with h' | h'
            · exact hy (t + 1) h' h
            · exact hyr (by rw [← h, show t + 1 = q by omega])
          exact hefree y (hE'o y hyi hy1)
      subst hyr
      rcases mem_E hmem hf hxe with rfl | rfl
      · -- `r` gave up `E r` for a better edge.
        have := hE'c (q - 1) (by omega)
        rw [show q - 1 + 1 = q by omega] at this
        rw [this]
        have := hgain (q - 1) (by omega)
        rw [show q - 1 + 1 = q by omega] at this
        exact this.le
      · -- `j` did not envy `r`.
        rw [hr, hE'o j hji hj_off]
        have : ¬ w j (B own j) < w j (B own r) := fun h => hqi ⟨j, h⟩
        rw [B_ownOf hE, B_ownOf hE] at this
        exact not_lt.1 this
    · push Not at heE
      have heU : e ∈ U own x := mem_U.2 ⟨ownOf_eq_none.2 heE, hxe⟩
      by_cases hxi : x = i
      · subst hxi
        rw [hE'i]
        exact hgmax e heU
      · have := h2 x e heU
        rw [B_ownOf hE] at this
        exact this.trans (hval x hxi)
  refine ⟨ownOf E', hor', hefx', fun a e he hlt => absurd hlt (not_lt.2 (h2' a e he)), s, E s,
    ?_, ?_, ?_⟩
  · rw [B_ownOf hinj', hE'o s hsi hs_off]
  · -- `s` is not envied: only `i` could envy it.
    refine not_env_ownOf hw hirr hinj' fun z hz hzs => ?_
    rw [hE'o s hsi hs_off] at hz ⊢
    rcases mem_E hmem hf hz with h | h
    · exact absurd h hzs
    · rw [h, hs, hE'i]
      exact hcase.trans (hgmax _ hU)
  · intro x hx
    rcases mem_E hmem hf hx with rfl | rfl
    · refine not_env_ownOf hw hirr hinj' fun z hz hzs => ?_
      rw [hE'o _ hsi hs_off] at hz ⊢
      rcases mem_E hmem hf hz with h | h
      · exact absurd h hzs
      · rw [h, hs, hE'i]
        exact hcase.trans (hgmax _ hU)
    · -- `i` is not envied: its edge was unallocated.
      rw [hs]
      refine not_env_ownOf hw hirr hinj' fun z hz hzi => ?_
      rw [hE'i] at hz ⊢
      have := h2 z g (mem_U.2 ⟨hgnone, hz⟩)
      rw [B_ownOf hE] at this
      exact this.trans (hval z hzi)

omit hmem hE hf in
-- An agent holding one edge is unenvied when the other endpoint does not prefer that edge.
private theorem not_env_of_singleton {own : Edge ι → Option ι} {y : ι} {e : Edge ι}
    (hB : B own y = {e}) (h : ∀ z ∈ e.1, z ≠ y → w z {e} ≤ w z (B own z)) :
    ¬ Env w own y := by
  rintro ⟨z, hz⟩
  rw [hB] at hz
  by_cases hzy : z = y
  · subst hzy
    rw [hB] at hz
    exact lt_irrefl _ hz
  by_cases hze : z ∈ e.1
  · exact absurd (h z hze hzy) (not_le.2 hz)
  · have : w z {e} = w z ∅ := by
      rw [← insert_empty_eq e]
      exact hirr z _ ∅ hze
    rw [this] at hz
    exact absurd (hw z (empty_subset _)) (not_le.2 hz)

-- The source's Lemma 11, first scenario: the chain of `a` ends at an unenvied `r` holding the edge
-- to `a`, and `r` is not safe for `a`. Rotate the edges around the cycle and give `a` its
-- unallocated edges too.
private theorem lemma11_cycle (h2 : P2 w (ownOf E)) {a : ι} (ha : Env w (ownOf E) a) {q : ℕ}
    (henv : ∀ t < q, Env w (ownOf E) (f^[t] a)) (hq : ¬ Env w (ownOf E) (f^[q] a))
    (hr : f (f^[q] a) = a) (hnsafe : ¬ Safe w (ownOf E) a (f^[q] a)) :
    ∃ own', IsOrient own' ∧ IsEFX w own' ∧ K2 w own' ∧ Special w own' := by
  classical
  set own := ownOf E
  have hq1 : 1 ≤ q := by
    by_contra h
    have : q = 0 := by omega
    subst this
    exact hq ha
  have hinj := chain_inj henv hq
  set r := f^[q] a with hr_def
  have hra : r ≠ a := fun h => hq (h ▸ ha)
  have hne_a : ∀ t < q, f^[t + 1] a ≠ a := fun t ht h =>
    absurd (hinj (t + 1) (by omega) 0 (by omega) h) (by omega)
  set E' := Function.update (shiftE E f a q) a (E r) with hE'_def
  have hE'a : E' a = E r := by simp [hE'_def]
  have hE'c : ∀ t < q, E' (f^[t + 1] a) = E (f^[t] a) := fun t ht => by
    rw [hE'_def, Function.update_of_ne (hne_a t ht), shiftE_apply henv hq ht]
  have hE'o : ∀ y, y ≠ a → (∀ t < q, f^[t + 1] a ≠ y) → E' y = E y := fun y hya hy => by
    rw [hE'_def, Function.update_of_ne hya, shiftE_of_not hy]
  have hr_chain : E' r = E (f^[q - 1] a) := by
    have := hE'c (q - 1) (by omega)
    rwa [show q - 1 + 1 = q by omega] at this
  have hgain : ∀ t < q, w (f^[t + 1] a) {E (f^[t + 1] a)} < w (f^[t + 1] a) {E (f^[t] a)} :=
    fun t ht => by
      have := env_ownOf hw hirr hE hmem hf (henv t ht)
      rwa [← Function.iterate_succ_apply' f t a] at this
  have hmem' : ∀ y, y ∈ (E' y).1 := fun y => by
    by_cases hya : y = a
    · subst hya
      rw [hE'a]
      have := (hf r).1
      rwa [hr] at this
    by_cases hy : ∃ t < q, f^[t + 1] a = y
    · obtain ⟨t, ht, rfl⟩ := hy
      rw [hE'c t ht, Function.iterate_succ_apply']
      exact (hf _).1
    · push Not at hy
      rw [hE'o y hya hy]
      exact hmem y
  have hcases : ∀ y, (y = a ∧ E' y = E r) ∨ (∃ t < q, f^[t + 1] a = y ∧ E' y = E (f^[t] a)) ∨
      (y ≠ a ∧ (∀ t < q, f^[t + 1] a ≠ y) ∧ E' y = E y) := fun y => by
    by_cases hya : y = a
    · exact Or.inl ⟨hya, hya ▸ hE'a⟩
    by_cases hy : ∃ t < q, f^[t + 1] a = y
    · obtain ⟨t, ht, rfl⟩ := hy
      exact Or.inr (Or.inl ⟨t, ht, rfl, hE'c t ht⟩)
    · push Not at hy
      exact Or.inr (Or.inr ⟨hya, hy, hE'o y hya hy⟩)
  have hr_off : ∀ y, y ≠ a → (∀ t < q, f^[t + 1] a ≠ y) → y ≠ r := fun y _ hy h =>
    hy (q - 1) (by omega) (by rw [show q - 1 + 1 = q by omega]; exact h.symm)
  have hinj' : Function.Injective E' := by
    intro y z hyz
    rcases hcases y with ⟨rfl, hy⟩ | ⟨t, ht, rfl, hy⟩ | ⟨hya, hy1, hy⟩ <;>
      rcases hcases z with ⟨rfl, hz⟩ | ⟨u, hu, rfl, hz⟩ | ⟨hza, hz1, hz⟩
    · rfl
    · rw [hy, hz] at hyz
      exact absurd (hinj q le_rfl u (by omega) (hE hyz)) (by omega)
    · rw [hy, hz] at hyz
      exact absurd (hE hyz).symm (hr_off z hza hz1)
    · rw [hy, hz] at hyz
      exact absurd (hinj q le_rfl t (by omega) (hE hyz).symm) (by omega)
    · rw [hy, hz] at hyz
      rw [hinj t (by omega) u (by omega) (hE hyz)]
    · rw [hy, hz] at hyz
      have h1 := hE hyz
      exfalso
      rcases Nat.eq_zero_or_pos t with h0 | hpos
      · subst h0
        exact hza h1.symm
      · exact hz1 (t - 1) (by omega) (by rw [show t - 1 + 1 = t by omega]; exact h1)
    · rw [hy, hz] at hyz
      exact absurd (hE hyz) (hr_off y hya hy1)
    · rw [hy, hz] at hyz
      have h1 := hE hyz
      exfalso
      rcases Nat.eq_zero_or_pos u with h0 | hpos
      · subst h0
        exact hya h1
      · exact hy1 (u - 1) (by omega) (by rw [show u - 1 + 1 = u by omega]; exact h1.symm)
    · rw [hy, hz] at hyz
      exact hE hyz
  -- Every value of `E'` is a value of `E`.
  have hrange : ∀ y, ∃ x, E x = E' y := fun y => by
    rcases hcases y with ⟨-, hy⟩ | ⟨t, -, -, hy⟩ | ⟨-, -, hy⟩
    · exact ⟨r, hy.symm⟩
    · exact ⟨_, hy.symm⟩
    · exact ⟨y, hy.symm⟩
  have hrange' : ∀ x, ∃ y, E' y = E x := fun x => by
    by_cases hxr : x = r
    · exact ⟨a, hxr ▸ hE'a⟩
    by_cases hx : ∃ t < q, f^[t] a = x
    · obtain ⟨t, ht, rfl⟩ := hx
      exact ⟨_, hE'c t ht⟩
    · push Not at hx
      refine ⟨x, hE'o x (fun h => hx 0 (by omega) h.symm) fun t ht h => ?_⟩
      rcases Nat.lt_or_ge (t + 1) q with h' | h'
      · exact hx (t + 1) h' h
      · exact hxr (by rw [← h, show t + 1 = q by omega])
  have hnotU : ∀ y, E' y ∉ U own a := fun y h => by
    obtain ⟨x, hx⟩ := hrange y
    have := (mem_U.1 h).1
    rw [← hx] at this
    rw [show own = ownOf E from rfl, ownOf_E hE] at this
    cases this
  -- The new state: `a` takes its unallocated edges as well.
  let own' : Edge ι → Option ι := fun g => if g ∈ U own a then some a else ownOf E' g
  have hBa : B own' a = insert (E r) (U own a) := by
    ext g
    simp only [mem_B, own', mem_insert]
    by_cases hg : g ∈ U own a
    · simp [hg]
    · simp only [hg, ↓reduceIte, or_false]
      constructor
      · intro h
        by_cases hgE : ∃ y, E' y = g
        · obtain ⟨y, rfl⟩ := hgE
          rw [ownOf_E hinj'] at h
          cases h
          exact hE'a
        · push Not at hgE
          rw [ownOf_eq_none.2 hgE] at h
          cases h
      · rintro rfl
        rw [← hE'a]
        exact ownOf_E hinj' a
  have hBy : ∀ y, y ≠ a → B own' y = {E' y} := fun y hya => by
    ext g
    simp only [mem_B, own', mem_singleton]
    constructor
    · intro h
      by_cases hg : g ∈ U own a
      · simp only [hg, ↓reduceIte, Option.some.injEq] at h
        exact absurd h.symm hya
      · simp only [hg, ↓reduceIte] at h
        by_cases hgE : ∃ z, E' z = g
        · obtain ⟨z, rfl⟩ := hgE
          rw [ownOf_E hinj'] at h
          cases h
          rfl
        · push Not at hgE
          rw [ownOf_eq_none.2 hgE] at h
          cases h
    · rintro rfl
      simp only [hnotU y, ↓reduceIte]
      exact ownOf_E hinj' y
  have hU' : ∀ x g, g ∈ U own' x → g ∈ U own x ∧ g ∉ U own a := fun x g hg => by
    obtain ⟨hg1, hxg⟩ := mem_U.1 hg
    simp only [own'] at hg1
    by_cases hga : g ∈ U own a
    · simp [hga] at hg1
    · simp only [hga, ↓reduceIte] at hg1
      refine ⟨mem_U.2 ⟨?_, hxg⟩, hga⟩
      apply ownOf_eq_none.2
      intro y hy
      obtain ⟨z, hz⟩ := hrange' y
      exact ownOf_eq_none.1 hg1 z (hz.trans hy)
  have hBown : ∀ y, B own y = {E y} := B_ownOf hE
  -- Every agent weakly gains, and `a` strictly.
  have hgain_a : w a (B own a) < w a (B own' a) := by
    rw [hBa, insert_eq]
    have := hnsafe
    simp only [Safe, hq, not_false_eq_true, true_and, not_le] at this
    rwa [hBown r] at this
  have hval : ∀ y, w y (B own y) ≤ w y (B own' y) := fun y => by
    by_cases hya : y = a
    · subst hya
      exact hgain_a.le
    rw [hBy y hya, hBown y]
    by_cases hy : ∃ t < q, f^[t + 1] a = y
    · obtain ⟨t, ht, rfl⟩ := hy
      rw [hE'c t ht]
      exact (hgain t ht).le
    · push Not at hy
      rw [hE'o y hya hy]
  have hEr : E r = edgeOf r a hra := by
    have := E_eq hmem hf r
    simp only [hr] at this
    exact this
  -- `a` is not envied.
  have hna : ¬ Env w own' a := by
    rintro ⟨z, hz⟩
    by_cases hza : z = a
    · subst hza
      exact lt_irrefl _ hz
    set e0 := edgeOf z a hza
    have hat : ∀ g ∈ B own' a, z ∈ g.1 → g = e0 := fun g hg hzg => by
      rw [hBa, mem_insert] at hg
      rcases hg with rfl | hg
      · rw [hEr] at hzg ⊢
        have hzr : z = r := by
          simp only [edgeOf, Sym2.mem_iff] at hzg
          exact hzg.resolve_right hza
        subst hzr
        rfl
      · exact eq_edgeOf hza hzg (mem_U.1 hg).2
    rw [w_eq_filter hirr hat] at hz
    by_cases he0 : e0 ∈ B own' a
    · have hfil : (B own' a).filter (· = e0) = {e0} := by
        ext g
        simp only [mem_filter, mem_singleton]
        exact ⟨fun h => h.2, by rintro rfl; exact ⟨he0, rfl⟩⟩
      rw [hfil] at hz
      rw [hBa, mem_insert] at he0
      rcases he0 with he0 | he0
      · -- `z = r`, which prefers its new edge.
        have hzr : z = r := by
          have h1 : z ∈ (E r).1 := by rw [← he0]; simp [e0, edgeOf]
          rw [hEr] at h1
          simp only [edgeOf, Sym2.mem_iff] at h1
          exact h1.resolve_right hza
        subst hzr
        rw [he0, hBy _ hra, hr_chain] at hz
        have := hgain (q - 1) (by omega)
        rw [show q - 1 + 1 = q by omega] at this
        exact lt_asymm hz this
      · have := h2 z e0 (mem_U.2 ⟨(mem_U.1 he0).1, by simp [e0, edgeOf]⟩)
        exact absurd (this.trans (hval z)) (not_le.2 hz)
    · have hfil : (B own' a).filter (· = e0) = ∅ := by
        ext g
        simp only [mem_filter, notMem_empty, iff_false, not_and]
        rintro hg rfl
        exact he0 hg
      rw [hfil] at hz
      exact absurd (hw z (empty_subset _)) (not_le.2 hz)
  -- The agents of the chain are not envied.
  have hnc : ∀ t < q, ¬ Env w own' (f^[t + 1] a) := fun t ht => by
    refine not_env_of_singleton hw hirr (by rw [hBy _ (hne_a t ht), hE'c t ht]) fun z hz hzy => ?_
    rcases mem_E hmem hf hz with rfl | h
    · have := hval (f^[t] a)
      rwa [hBown] at this
    · rw [← Function.iterate_succ_apply' f t a] at h
      exact absurd h hzy
  have hor' : IsOrient own' := fun g c hg => by
    simp only [own'] at hg
    by_cases hga : g ∈ U own a
    · simp only [hga, ↓reduceIte, Option.some.injEq] at hg
      subst hg
      exact (mem_U.1 hga).2
    · simp only [hga, ↓reduceIte] at hg
      exact orient_ownOf hinj' hmem' g c hg
  have hefx' : IsEFX w own' := efx_of_single hw fun b hb g hg => by
    have hba : b ≠ a := fun h => hna (h ▸ hb)
    rw [hBy b hba] at hg ⊢
    rw [mem_singleton.1 hg]
    simp
  have h2' : P2 w own' := fun x g hg => by
    obtain ⟨hgx, hga⟩ := hU' x g hg
    have hxa : x ≠ a := fun h => hga (h ▸ hgx)
    have := h2 x g hgx
    exact this.trans (hval x)
  refine ⟨own', hor', hefx', fun b e he hlt => absurd hlt (not_lt.2 (h2' b e he)), r,
    E (f^[q - 1] a), by rw [hBy r hra, hr_chain], ?_, fun x hx => ?_⟩
  · have := hnc (q - 1) (by omega)
    rwa [show q - 1 + 1 = q by omega] at this
  · rcases mem_E hmem hf hx with rfl | rfl
    · rcases Nat.eq_zero_or_pos (q - 1) with h0 | hpos
      · rw [h0]
        exact hna
      · have := hnc (q - 1 - 1) (by omega)
        rwa [show q - 1 - 1 + 1 = q - 1 by omega] at this
    · rw [← Function.iterate_succ_apply' f, show (q - 1).succ = q by omega]
      have := hnc (q - 1) (by omega)
      rwa [show q - 1 + 1 = q by omega] at this


-- The source's Lemma 11, second scenario, Case 2: as in Case 1, but `i` strictly prefers the edge
-- to `s`. Shift both chains, give `i` its best unallocated edge (now possibly the edge to `s`),
-- and give `j` its unallocated edges and the edge to `r`.
private theorem lemma11_case2 (h2 : P2 w (ownOf E)) {i j : ι} (hij : i ≠ j)
    (hi : Env w (ownOf E) i) (hj : Env w (ownOf E) j) (hU : edgeOf i j hij ∈ U (ownOf E) i)
    {q p : ℕ} (henvi : ∀ t < q, Env w (ownOf E) (f^[t] i)) (hqi : ¬ Env w (ownOf E) (f^[q] i))
    (henvj : ∀ t < p, Env w (ownOf E) (f^[t] j)) (hpj : ¬ Env w (ownOf E) (f^[p] j))
    (hr : f (f^[q] i) = j) (hs : f (f^[p] j) = i) (hnsafe : ¬ Safe w (ownOf E) j (f^[q] i))
    (hcase : w i {edgeOf i j hij} < w i {E (f^[p] j)}) :
    ∃ own', IsOrient own' ∧ IsEFX w own' ∧ K2 w own' ∧ Special w own' := by
  classical
  set own := ownOf E
  have hBown : ∀ y, B own y = {E y} := B_ownOf hE
  have hq1 : 1 ≤ q := by
    by_contra h
    have : q = 0 := by omega
    subst this
    exact hqi hi
  have hp1 : 1 ≤ p := by
    by_contra h
    have : p = 0 := by omega
    subst this
    exact hpj hj
  have hinj := chain_inj henvi hqi
  have hinjj := chain_inj henvj hpj
  set r := f^[q] i with hr_def
  set s := f^[p] j with hs_def
  have hdisj := chains_disjoint henvi hqi henvj hpj (by rw [hr, hs]; exact Ne.symm hij)
  have hne_i : ∀ t < q, f^[t + 1] i ≠ i := fun t ht h =>
    absurd (hinj (t + 1) (by omega) 0 (by omega) h) (by omega)
  have hne_j : ∀ u < p, f^[u + 1] j ≠ j := fun u hu h =>
    absurd (hinjj (u + 1) (by omega) 0 (by omega) h) (by omega)
  have hi_offj : ∀ u < p, f^[u + 1] j ≠ i := fun u hu h =>
    hdisj 0 (by omega) (u + 1) (by omega) h.symm
  have hj_offi : ∀ t < q, f^[t + 1] i ≠ j := fun t ht h => hdisj (t + 1) (by omega) 0 (by omega) h
  have hci_cj : ∀ t < q, ∀ u < p, f^[t + 1] i ≠ f^[u + 1] j := fun t ht u hu =>
    hdisj (t + 1) (by omega) (u + 1) (by omega)
  have hri : r ≠ i := fun h => hqi (h ▸ hi)
  have hrj : r ≠ j := fun h => hqi (h ▸ hj)
  have hsi : s ≠ i := fun h => hpj (h ▸ hi)
  have hsj : s ≠ j := fun h => hpj (h ▸ hj)
  have hEr : E r = edgeOf r j hrj := by
    have := E_eq hmem hf r
    simp only [hr] at this
    exact this
  have hEs : E s = edgeOf s i hsi := by
    have := E_eq hmem hf s
    simp only [hs] at this
    exact this
  -- `i`'s best edge among its unallocated edges and the edge to `s`.
  obtain ⟨g, hgmem, hgmax⟩ := exists_max_image (insert (E s) (U own i)) (fun g => w i {g})
    ⟨E s, mem_insert_self _ _⟩
  have hgEs : w i {E s} ≤ w i {g} := hgmax _ (mem_insert_self _ _)
  have hig : i ∈ g.1 := by
    rcases mem_insert.1 hgmem with rfl | h
    · rw [hEs]
      simp [edgeOf]
    · exact (mem_U.1 h).2
  have hjg : j ∉ g.1 := fun hjg => by
    have := eq_edgeOf hij hig hjg
    rw [this] at hgEs
    linarith
  have hg_range : ∀ y, E y = g → y = s := fun y hy => by
    rcases mem_insert.1 hgmem with h | h
    · exact hE (hy.trans h)
    · have := (mem_U.1 h).1
      rw [← hy, show own = ownOf E from rfl, ownOf_E hE] at this
      cases this
  set E2 := shiftE (shiftE E f i q) f j p with hE2_def
  set E' := Function.update (Function.update E2 i g) j (E r) with hE'_def
  have hE'j : E' j = E r := by simp [hE'_def]
  have hE'i : E' i = g := by simp [hE'_def, hij]
  have hE'ci : ∀ t < q, E' (f^[t + 1] i) = E (f^[t] i) := fun t ht => by
    rw [hE'_def, Function.update_of_ne (hj_offi t ht), Function.update_of_ne (hne_i t ht),
      hE2_def, shiftE_of_not fun u hu h => hci_cj t ht u hu h.symm, shiftE_apply henvi hqi ht]
  have hE'cj : ∀ u < p, E' (f^[u + 1] j) = E (f^[u] j) := fun u hu => by
    rw [hE'_def, Function.update_of_ne (hne_j u hu), Function.update_of_ne (hi_offj u hu),
      hE2_def, shiftE_apply henvj hpj hu, shiftE_of_not fun t ht h =>
        hdisj (t + 1) (by omega) u (by omega) h]
  have hE'o : ∀ y, y ≠ i → y ≠ j → (∀ t < q, f^[t + 1] i ≠ y) → (∀ u < p, f^[u + 1] j ≠ y) →
      E' y = E y := fun y hyi hyj h1 h2 => by
    rw [hE'_def, Function.update_of_ne hyj, Function.update_of_ne hyi, hE2_def,
      shiftE_of_not h2, shiftE_of_not h1]
  have hgain_i : ∀ t < q, w (f^[t + 1] i) {E (f^[t + 1] i)} < w (f^[t + 1] i) {E (f^[t] i)} :=
    fun t ht => by
      have := env_ownOf hw hirr hE hmem hf (henvi t ht)
      rwa [← Function.iterate_succ_apply' f t i] at this
  have hgain_j : ∀ u < p, w (f^[u + 1] j) {E (f^[u + 1] j)} < w (f^[u + 1] j) {E (f^[u] j)} :=
    fun u hu => by
      have := env_ownOf hw hirr hE hmem hf (henvj u hu)
      rwa [← Function.iterate_succ_apply' f u j] at this
  -- The five kinds of agents.
  have hcases : ∀ y, (y = i ∧ E' y = g) ∨ (y = j ∧ E' y = E r) ∨
      (∃ t < q, f^[t + 1] i = y ∧ E' y = E (f^[t] i)) ∨
      (∃ u < p, f^[u + 1] j = y ∧ E' y = E (f^[u] j)) ∨
      (y ≠ i ∧ y ≠ j ∧ (∀ t < q, f^[t + 1] i ≠ y) ∧ (∀ u < p, f^[u + 1] j ≠ y) ∧
        E' y = E y) := fun y => by
    by_cases hyi : y = i
    · exact Or.inl ⟨hyi, hyi ▸ hE'i⟩
    by_cases hyj : y = j
    · exact Or.inr (Or.inl ⟨hyj, hyj ▸ hE'j⟩)
    by_cases h1 : ∃ t < q, f^[t + 1] i = y
    · obtain ⟨t, ht, rfl⟩ := h1
      exact Or.inr (Or.inr (Or.inl ⟨t, ht, rfl, hE'ci t ht⟩))
    by_cases h2 : ∃ u < p, f^[u + 1] j = y
    · obtain ⟨u, hu, rfl⟩ := h2
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨u, hu, rfl, hE'cj u hu⟩)))
    push Not at h1 h2
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hyi, hyj, h1, h2, hE'o y hyi hyj h1 h2⟩)))
  -- Which agents `E` values come from.
  have hr_ci : ∀ y, (∀ t < q, f^[t + 1] i ≠ y) → y ≠ r := fun y hy h =>
    hy (q - 1) (by omega) (by rw [show q - 1 + 1 = q by omega]; exact h.symm)
  have hs_cj : ∀ y, (∀ u < p, f^[u + 1] j ≠ y) → y ≠ s := fun y hy h =>
    hy (p - 1) (by omega) (by rw [show p - 1 + 1 = p by omega]; exact h.symm)
  have hpre_i : ∀ t < q, ∀ y, f^[t] i = y → y = i ∨ ∃ t' < q, f^[t' + 1] i = y := by
    intro t ht y hy
    rcases Nat.eq_zero_or_pos t with h0 | hpos
    · subst h0
      exact Or.inl hy.symm
    · exact Or.inr ⟨t - 1, by omega, by rw [show t - 1 + 1 = t by omega]; exact hy⟩
  have hpre_j : ∀ u < p, ∀ y, f^[u] j = y → y = j ∨ ∃ u' < p, f^[u' + 1] j = y := by
    intro u hu y hy
    rcases Nat.eq_zero_or_pos u with h0 | hpos
    · subst h0
      exact Or.inl hy.symm
    · exact Or.inr ⟨u - 1, by omega, by rw [show u - 1 + 1 = u by omega]; exact hy⟩
  have hrs : r ≠ s := fun h => by
    have := hr
    rw [h, hs] at this
    exact hij this
  have hinj' : Function.Injective E' := by
    intro y z hyz
    rcases hcases y with ⟨rfl, hy⟩ | ⟨rfl, hy⟩ | ⟨t, ht, rfl, hy⟩ | ⟨u, hu, rfl, hy⟩ |
        ⟨hyi, hyj, hy1, hy2, hy⟩ <;>
      rcases hcases z with ⟨rfl, hz⟩ | ⟨rfl, hz⟩ | ⟨t', ht', rfl, hz⟩ | ⟨u', hu', rfl, hz⟩ |
        ⟨hzi, hzj, hz1, hz2, hz⟩ <;>
      simp only [hy, hz] at hyz
    -- `y = i`
    · rfl
    · exact absurd (hg_range r hyz.symm) hrs
    · exact absurd (hg_range _ hyz.symm) (hdisj t' (by omega) p le_rfl)
    · exact absurd (hinjj u' (by omega) p le_rfl (hg_range _ hyz.symm)) (by omega)
    · exact absurd (hg_range z hyz.symm) (hs_cj z hz2)
    -- `y = j`
    · exact absurd (hg_range r hyz) hrs
    · rfl
    · exact absurd (hinj q le_rfl t' (by omega) (hE hyz)) (by omega)
    · exact absurd (hE hyz) (hdisj q le_rfl u' (by omega))
    · exact absurd (hE hyz).symm (hr_ci z hz1)
    -- `y` on `i`'s chain
    · exact absurd (hg_range _ hyz) (hdisj t (by omega) p le_rfl)
    · exact absurd (hinj q le_rfl t (by omega) (hE hyz).symm) (by omega)
    · rw [hinj t (by omega) t' (by omega) (hE hyz)]
    · exact absurd (hE hyz) (hdisj t (by omega) u' (by omega))
    · exfalso
      rcases hpre_i t ht z (hE hyz) with h | ⟨t'', ht'', h⟩
      · exact hzi h
      · exact hz1 t'' ht'' h
    -- `y` on `j`'s chain
    · exact absurd (hinjj u (by omega) p le_rfl (hg_range _ hyz)) (by omega)
    · exact absurd (hE hyz).symm (hdisj q le_rfl u (by omega))
    · exact absurd (hE hyz).symm (hdisj t' (by omega) u (by omega))
    · rw [hinjj u (by omega) u' (by omega) (hE hyz)]
    · exfalso
      rcases hpre_j u hu z (hE hyz) with h | ⟨u'', hu'', h⟩
      · exact hzj h
      · exact hz2 u'' hu'' h
    -- the others
    · exact absurd (hg_range y hyz) (hs_cj y hy2)
    · exact absurd (hE hyz) (hr_ci y hy1)
    · exfalso
      rcases hpre_i t' ht' y (hE hyz).symm with h | ⟨t'', ht'', h⟩
      · exact hyi h
      · exact hy1 t'' ht'' h
    · exfalso
      rcases hpre_j u' hu' y (hE hyz).symm with h | ⟨u'', hu'', h⟩
      · exact hyj h
      · exact hy2 u'' hu'' h
    · exact hE hyz
  have hmem' : ∀ y, y ∈ (E' y).1 := fun y => by
    rcases hcases y with ⟨rfl, hy⟩ | ⟨rfl, hy⟩ | ⟨t, ht, rfl, hy⟩ | ⟨u, hu, rfl, hy⟩ |
        ⟨-, -, -, -, hy⟩ <;> rw [hy]
    · exact hig
    · rw [hEr]
      simp [edgeOf]
    · rw [Function.iterate_succ_apply']
      exact (hf _).1
    · rw [Function.iterate_succ_apply']
      exact (hf _).1
    · exact hmem y
  -- Every value of `E` except possibly `E s` is a value of `E'`.
  have hrange' : ∀ x, x ≠ s → ∃ y, E' y = E x := fun x hxs => by
    by_cases hxr : x = r
    · exact ⟨j, hxr ▸ hE'j⟩
    by_cases hx1 : ∃ t < q, f^[t] i = x
    · obtain ⟨t, ht, rfl⟩ := hx1
      exact ⟨_, hE'ci t ht⟩
    by_cases hx2 : ∃ u < p, f^[u] j = x
    · obtain ⟨u, hu, rfl⟩ := hx2
      exact ⟨_, hE'cj u hu⟩
    push Not at hx1 hx2
    refine ⟨x, hE'o x (fun h => hx1 0 (by omega) h.symm) (fun h => hx2 0 (by omega) h.symm)
      (fun t ht h => ?_) (fun u hu h => ?_)⟩
    · rcases Nat.lt_or_ge (t + 1) q with h' | h'
      · exact hx1 (t + 1) h' h
      · exact hxr (by rw [← h, show t + 1 = q by omega])
    · rcases Nat.lt_or_ge (u + 1) p with h' | h'
      · exact hx2 (u + 1) h' h
      · exact hxs (by rw [← h, show u + 1 = p by omega])
  have hrange : ∀ y, y ≠ i → ∃ x, E x = E' y := fun y hyi => by
    rcases hcases y with ⟨h, -⟩ | ⟨-, hy⟩ | ⟨t, -, -, hy⟩ | ⟨u, -, -, hy⟩ | ⟨-, -, -, -, hy⟩
    · exact absurd h hyi
    · exact ⟨r, hy.symm⟩
    · exact ⟨_, hy.symm⟩
    · exact ⟨_, hy.symm⟩
    · exact ⟨y, hy.symm⟩
  set W := insert (E r) (U own j) with hW
  have hnotW : ∀ y, y ≠ j → E' y ∉ W := fun y hyj h => by
    rcases mem_insert.1 h with h | h
    · exact hyj (hinj' (h.trans hE'j.symm))
    · by_cases hyi : y = i
      · subst hyi
        rw [hE'i] at h
        exact hjg (mem_U.1 h).2
      · obtain ⟨x, hx⟩ := hrange y hyi
        have := (mem_U.1 h).1
        rw [← hx, show own = ownOf E from rfl, ownOf_E hE] at this
        cases this
  let own' : Edge ι → Option ι := fun g' => if g' ∈ W then some j else ownOf E' g'
  have hBj : B own' j = W := by
    ext g'
    simp only [mem_B, own']
    by_cases hg' : g' ∈ W
    · simp [hg']
    · simp only [hg', ↓reduceIte, iff_false]
      intro h
      by_cases hgE : ∃ y, E' y = g'
      · obtain ⟨y, rfl⟩ := hgE
        rw [ownOf_E hinj'] at h
        cases h
        exact hg' (hE'j ▸ mem_insert_self _ _)
      · push Not at hgE
        rw [ownOf_eq_none.2 hgE] at h
        cases h
  have hBy : ∀ y, y ≠ j → B own' y = {E' y} := fun y hyj => by
    ext g'
    simp only [mem_B, own', mem_singleton]
    constructor
    · intro h
      by_cases hg' : g' ∈ W
      · simp only [hg', ↓reduceIte, Option.some.injEq] at h
        exact absurd h.symm hyj
      · simp only [hg', ↓reduceIte] at h
        by_cases hgE : ∃ z, E' z = g'
        · obtain ⟨z, rfl⟩ := hgE
          rw [ownOf_E hinj'] at h
          cases h
          rfl
        · push Not at hgE
          rw [ownOf_eq_none.2 hgE] at h
          cases h
    · rintro rfl
      simp only [hnotW y hyj, ↓reduceIte]
      exact ownOf_E hinj' y
  have hU' : ∀ x g', g' ∈ U own' x → x ∈ g'.1 ∧ g' ∉ W ∧ ∀ y, E' y ≠ g' := fun x g' hg' => by
    obtain ⟨hg1, hxg⟩ := mem_U.1 hg'
    simp only [own'] at hg1
    by_cases hgW : g' ∈ W
    · simp [hgW] at hg1
    · simp only [hgW, ↓reduceIte] at hg1
      exact ⟨hxg, hgW, ownOf_eq_none.1 hg1⟩
  -- Values.
  have hgain_jj : w j (B own j) < w j (B own' j) := by
    rw [hBj, hW, insert_eq]
    have := hnsafe
    simp only [Safe, hqi, not_false_eq_true, true_and, not_le] at this
    rwa [hBown r] at this
  have hval : ∀ y, y ≠ i → w y (B own y) ≤ w y (B own' y) := fun y hyi => by
    by_cases hyj : y = j
    · subst hyj
      exact hgain_jj.le
    rw [hBy y hyj, hBown y]
    rcases hcases y with ⟨h, -⟩ | ⟨h, -⟩ | ⟨t, ht, rfl, hy⟩ | ⟨u, hu, rfl, hy⟩ | ⟨-, -, -, -, hy⟩
    · exact absurd h hyi
    · exact absurd h hyj
    · rw [hy]
      exact (hgain_i t ht).le
    · rw [hy]
      exact (hgain_j u hu).le
    · rw [hy]
  -- `j` is not envied.
  have hnj : ¬ Env w own' j := by
    rintro ⟨z, hz⟩
    by_cases hzj : z = j
    · subst hzj
      exact lt_irrefl _ hz
    set e0 := edgeOf z j hzj
    have hat : ∀ g' ∈ B own' j, z ∈ g'.1 → g' = e0 := fun g' hg' hzg => by
      rw [hBj, hW, mem_insert] at hg'
      rcases hg' with rfl | hg'
      · rw [hEr] at hzg ⊢
        have hzr : z = r := by
          simp only [edgeOf, Sym2.mem_iff] at hzg
          exact hzg.resolve_right hzj
        subst hzr
        rfl
      · exact eq_edgeOf hzj hzg (mem_U.1 hg').2
    rw [w_eq_filter hirr hat] at hz
    by_cases he0 : e0 ∈ B own' j
    · have hfil : (B own' j).filter (· = e0) = {e0} := by
        ext g'
        simp only [mem_filter, mem_singleton]
        exact ⟨fun h => h.2, by rintro rfl; exact ⟨he0, rfl⟩⟩
      rw [hfil] at hz
      rw [hBj, hW, mem_insert] at he0
      rcases he0 with he0 | he0
      · have hzr : z = r := by
          have h1 : z ∈ (E r).1 := by rw [← he0]; simp [e0, edgeOf]
          rw [hEr] at h1
          simp only [edgeOf, Sym2.mem_iff] at h1
          exact h1.resolve_right hzj
        subst hzr
        have hr' : E' r = E (f^[q - 1] i) := by
          have := hE'ci (q - 1) (by omega)
          rwa [show q - 1 + 1 = q by omega] at this
        rw [he0, hBy _ hrj, hr'] at hz
        have := hgain_i (q - 1) (by omega)
        rw [show q - 1 + 1 = q by omega] at this
        exact lt_asymm hz this
      · by_cases hzi : z = i
        · -- `i` prefers its new edge to the edge to `j`.
          subst hzi
          rw [hBy _ hij, hE'i] at hz
          have he0' : e0 = edgeOf z j hij := rfl
          rw [he0'] at hz
          linarith
        · have := h2 z e0 (mem_U.2 ⟨(mem_U.1 he0).1, by simp [e0, edgeOf]⟩)
          exact absurd (this.trans (hval z hzi)) (not_le.2 hz)
    · have hfil : (B own' j).filter (· = e0) = ∅ := by
        ext g'
        simp only [mem_filter, notMem_empty, iff_false, not_and]
        rintro hg' rfl
        exact he0 hg'
      rw [hfil] at hz
      exact absurd (hw z (empty_subset _)) (not_le.2 hz)
  have hor' : IsOrient own' := fun g' c hg' => by
    simp only [own'] at hg'
    by_cases hgW : g' ∈ W
    · simp only [hgW, ↓reduceIte, Option.some.injEq] at hg'
      subst hg'
      rcases mem_insert.1 hgW with rfl | h
      · rw [hEr]
        simp [edgeOf]
      · exact (mem_U.1 h).2
    · simp only [hgW, ↓reduceIte] at hg'
      exact orient_ownOf hinj' hmem' g' c hg'
  have hefx' : IsEFX w own' := efx_of_single hw fun b hb g' hg' => by
    have hbj : b ≠ j := fun h => hnj (h ▸ hb)
    rw [hBy b hbj] at hg' ⊢
    rw [mem_singleton.1 hg']
    simp
  have h2' : P2 w own' := by
    intro x g' hg'
    obtain ⟨hxg, hgW, hgfree⟩ := hU' x g' hg'
    have hxj : x ≠ j := by
      rintro rfl
      by_cases hgE : ∃ y, E y = g'
      · obtain ⟨y, rfl⟩ := hgE
        by_cases hys : y = s
        · subst hys
          rw [hEs] at hxg
          simp only [edgeOf, Sym2.mem_iff] at hxg
          rcases hxg with h | h
          · exact hsj h.symm
          · exact hij h.symm
        · obtain ⟨z, hz⟩ := hrange' y hys
          exact hgfree z hz
      · push Not at hgE
        exact hgW (mem_insert_of_mem (mem_U.2 ⟨ownOf_eq_none.2 hgE, hxg⟩))
    rw [hBy x hxj]
    by_cases hgE : ∃ y, E y = g'
    · obtain ⟨y, rfl⟩ := hgE
      have hys : y = s := by
        by_contra hys
        obtain ⟨z, hz⟩ := hrange' y hys
        exact hgfree z hz
      subst hys
      rw [hEs] at hxg
      simp only [edgeOf, Sym2.mem_iff] at hxg
      rcases hxg with rfl | rfl
      · -- `s` gave up its edge for a better one.
        have hs' : E' (f^[p] j) = E (f^[p - 1] j) := by
          have := hE'cj (p - 1) (by omega)
          rwa [show p - 1 + 1 = p by omega] at this
        rw [hs']
        have := hgain_j (p - 1) (by omega)
        rw [show p - 1 + 1 = p by omega] at this
        exact this.le
      · rw [hE'i]
        exact hgEs
    · push Not at hgE
      have hgU : g' ∈ U own x := mem_U.2 ⟨ownOf_eq_none.2 hgE, hxg⟩
      by_cases hxi : x = i
      · subst hxi
        rw [hE'i]
        exact hgmax g' (mem_insert_of_mem hgU)
      · have := h2 x g' hgU
        rw [hBown] at this
        have h' := hval x hxi
        rw [hBown, hBy x hxj] at h'
        exact this.trans h'
  refine ⟨own', hor', hefx', fun b e he hlt => absurd hlt (not_lt.2 (h2' b e he)), f j, E j,
    ?_, ?_, fun x hx => ?_⟩
  · have := hE'cj 0 (by omega)
    simp only [Function.iterate_zero, id_eq, zero_add, Function.iterate_one] at this
    rw [hBy _ (hf j).2, this]
  · have hEj' : E' (f j) = E j := by
      have := hE'cj 0 (by omega)
      simpa using this
    refine not_env_of_singleton hw hirr (by rw [hBy _ (hf j).2, hEj']) fun z hz hzy => ?_
    rcases mem_E hmem hf hz with rfl | h
    · have := hgain_jj
      rw [hBown] at this
      exact this.le
    · exact absurd h hzy
  · rcases mem_E hmem hf hx with rfl | rfl
    · exact hnj
    · have hEj' : E' (f j) = E j := by
        have := hE'cj 0 (by omega)
        simpa using this
      refine not_env_of_singleton hw hirr (by rw [hBy _ (hf j).2, hEj']) fun z hz hzy => ?_
      rcases mem_E hmem hf hz with rfl | h
      · have := hgain_jj
        rw [hBown] at this
        exact this.le
      · exact absurd h hzy


omit hw hmem hE hf in
-- The source's Claim 10 for a single-edge orientation with property (3): an unenvied agent is safe
-- for every envied agent off its edge.
private theorem safe_of (h3 : P3 w (ownOf E)) {k x : ι} (hk : ¬ Env w (ownOf E) k)
    (hx : Env w (ownOf E) x) (hxk : x ∉ (E k).1) (hEinj : Function.Injective E) :
    Safe w (ownOf E) x k := by
  refine ⟨hk, ?_⟩
  calc w x (B (ownOf E) k ∪ U (ownOf E) x) = w x (U (ownOf E) x) := by
        refine w_congr hirr x fun e hex => ?_
        rw [B_ownOf hEinj, mem_union, mem_singleton]
        constructor
        · rintro (rfl | h)
          · exact absurd hex hxk
          · exact h
        · exact Or.inr
    _ ≤ w x (B (ownOf E) x) := h3 x hx

-- The source's Lemma 11: from the initial orientation with property (3) but not (4), reach a
-- state with the invariants and a special agent.
private theorem lemma11 (h2 : P2 w (ownOf E))
    (hchain : ∀ b, ∃ t, ¬ Env w (ownOf E) (f^[t] b)) (h3 : P3 w (ownOf E))
    (h4 : ¬ P4 w (ownOf E)) :
    ∃ own', IsOrient own' ∧ IsEFX w own' ∧ K2 w own' ∧ Special w own' := by
  classical
  simp only [P4, not_forall, not_exists] at h4
  obtain ⟨e, he, hall, hno⟩ := h4
  obtain ⟨⟨i, j⟩, hij_eq⟩ := Quot.exists_rep e.1
  have hij : i ≠ j := by
    have := e.2
    rw [← hij_eq] at this
    simpa using this
  have hie : i ∈ e.1 := by rw [← hij_eq]; exact Sym2.mem_mk_left i j
  have hje : j ∈ e.1 := by rw [← hij_eq]; exact Sym2.mem_mk_right i j
  have hee : e = edgeOf i j hij := eq_edgeOf hij hie hje
  have hi := hall i hie
  have hj := hall j hje
  have hU : edgeOf i j hij ∈ U (ownOf E) i := by
    rw [← hee]
    exact mem_U.2 ⟨he, hie⟩
  have hno' : ∀ k, ¬ (Safe w (ownOf E) i k ∧ Safe w (ownOf E) j k) := fun k ⟨h1, h2⟩ => by
    obtain ⟨x, hx, hnot⟩ := hno k
    rcases (by rw [← hij_eq] at hx; simpa using hx : x = i ∨ x = j) with rfl | rfl
    · exact hnot h1
    · exact hnot h2
  -- The chains of `i` and `j`.
  set q := Nat.find (hchain i)
  have hqi : ¬ Env w (ownOf E) (f^[q] i) := Nat.find_spec (hchain i)
  have henvi : ∀ t < q, Env w (ownOf E) (f^[t] i) := fun t ht => by
    have := Nat.find_min (hchain i) ht
    push Not at this
    exact this
  set p := Nat.find (hchain j)
  have hpj : ¬ Env w (ownOf E) (f^[p] j) := Nat.find_spec (hchain j)
  have henvj : ∀ t < p, Env w (ownOf E) (f^[t] j) := fun t ht => by
    have := Nat.find_min (hchain j) ht
    push Not at this
    exact this
  set r := f^[q] i
  set s := f^[p] j
  have hri : r ≠ i := fun h => hqi (h ▸ hi)
  have hrj : r ≠ j := fun h => hqi (h ▸ hj)
  have hsi : s ≠ i := fun h => hpj (h ▸ hi)
  have hsj : s ≠ j := fun h => hpj (h ▸ hj)
  have hsafe : ∀ {k x}, ¬ Env w (ownOf E) k → Env w (ownOf E) x → x ≠ k → x ≠ f k →
      Safe w (ownOf E) x k := fun hk hx hxk hxf =>
    safe_of hirr h3 hk hx (fun h => (mem_E hmem hf h).elim hxk hxf) hE
  -- The end of each chain holds the edge to `i` or to `j`.
  have hfr : f r = i ∨ f r = j := by
    by_contra h
    push Not at h
    exact hno' r ⟨hsafe hqi hi (Ne.symm hri) (Ne.symm h.1),
      hsafe hqi hj (Ne.symm hrj) (Ne.symm h.2)⟩
  have hfs : f s = i ∨ f s = j := by
    by_contra h
    push Not at h
    exact hno' s ⟨hsafe hpj hi (Ne.symm hsi) (Ne.symm h.1),
      hsafe hpj hj (Ne.symm hsj) (Ne.symm h.2)⟩
  rcases hfr with hfr | hfr
  · refine lemma11_cycle hw hirr hmem hE hf h2 hi henvi hqi hfr fun hs' => ?_
    exact hno' r ⟨hs', hsafe hqi hj (Ne.symm hrj) (by rw [hfr]; exact Ne.symm hij)⟩
  rcases hfs with hfs | hfs
  · rcases lt_or_ge (w i {edgeOf i j hij}) (w i {E s}) with hc | hc
    · exact lemma11_case2 hw hirr hmem hE hf h2 hij hi hj hU henvi hqi henvj hpj hfr hfs
        (fun hs' => hno' r ⟨hsafe hqi hi (Ne.symm hri) (by rw [hfr]; exact hij), hs'⟩) hc
    · exact lemma11_case1 hw hirr hmem hE hf h2 hij hi hU henvi hqi henvj hpj hfr hfs hc
  · refine lemma11_cycle hw hirr hmem hE hf h2 hj henvj hpj hfs fun hs' => ?_
    exact hno' s ⟨hsafe hpj hi (Ne.symm hsi) (by rw [hfs]; exact hij), hs'⟩

end Lemma11

/-! ### The complete graph -/

section Complete

variable (hw : ∀ i, Monotone (w i)) (hirr : ∀ i (e : Edge ι) S, i ∉ e.1 → w i (insert e S) = w i S)
include hw hirr

omit hw hirr [DecidableEq ι] in
-- With at most two agents there is at most one edge.
private theorem edge_eq_of_card_le (hcard : Fintype.card ι ≤ 2) (e e' : Edge ι) : e = e' := by
  classical
  obtain ⟨⟨a, b⟩, hab⟩ := Quot.exists_rep e.1
  obtain ⟨⟨c, d⟩, hcd⟩ := Quot.exists_rep e'.1
  have hne : a ≠ b := by
    have := e.2
    rw [← hab] at this
    simpa using this
  have hne' : c ≠ d := by
    have := e'.2
    rw [← hcd] at this
    simpa using this
  have hcover : ∀ x, x = a ∨ x = b := fun x => by
    by_contra h
    push Not at h
    have : ({x, a, b} : Finset ι).card = 3 := by
      rw [card_insert_of_notMem (by simp [h.1, h.2]), card_pair hne]
    have := card_le_univ ({x, a, b} : Finset ι)
    omega
  apply Subtype.ext
  rw [← hab, ← hcd]
  change s(a, b) = s(c, d)
  rcases hcover c with rfl | rfl <;> rcases hcover d with rfl | rfl
  · exact absurd rfl hne'
  · rfl
  · exact Sym2.eq_swap
  · exact absurd rfl hne'

-- The source's Theorem 3 on the complete graph: a complete EFX allocation exists.
private theorem exists_complete_efx : ∃ A : Edge ι → ι, ∀ a b, ∀ g ∈ univ.filter (fun e => A e = b),
    w a ((univ.filter fun e => A e = b).erase g) ≤ w a (univ.filter fun e => A e = a) := by
  classical
  by_cases hcard : 3 ≤ Fintype.card ι
  · obtain ⟨E, hmem, hE, h2, hchainF⟩ := exists_initial hw hirr hcard
    let f : ι → ι := fun a => Sym2.Mem.other (hmem a)
    have hf : ∀ a, f a ∈ (E a).1 ∧ f a ≠ a := fun a =>
      ⟨Sym2.other_mem (hmem a), Sym2.other_ne (E a).2 (hmem a)⟩
    have hchain := hchainF f hf
    have hor0 := orient_ownOf hE hmem
    have hefx0 := efx_ownOf hw hE
    have hfinal : ∀ own', IsOrient own' → IsEFX w own' → K2 w own' → Special w own' →
        ∃ A : Edge ι → ι, ∀ a b, ∀ g ∈ univ.filter (fun e => A e = b),
          w a ((univ.filter fun e => A e = b).erase g) ≤
            w a (univ.filter fun e => A e = a) := fun own' h1 h2' h3 h4 => by
      obtain ⟨own, hor, hefx, h2'', h4'⟩ := exists_final hw hirr h1 h2' h3 h4
      exact exists_complete hw hirr hor hefx h2'' h4'
    by_cases h3 : P3 w (ownOf E)
    · by_cases h4 : P4 w (ownOf E)
      · exact exists_complete hw hirr hor0 hefx0 h2 h4
      · obtain ⟨own', h1, h2', h3', h4'⟩ := lemma11 hw hirr hmem hE hf h2 hchain h3 h4
        exact hfinal own' h1 h2' h3' h4'
    · obtain ⟨own', h1, h2', h3', h4'⟩ := special_of_not_p3 hw hirr hor0 hefx0 h2 h3
      exact hfinal own' h1 h2' h3' h4'
  · push Not at hcard
    refine ⟨fun e => (Quot.out e.1).1, fun a b g hg => ?_⟩
    have : (univ.filter fun e : Edge ι => (Quot.out e.1).1 = b).erase g = ∅ := by
      ext e
      simp only [mem_erase, mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_and]
      intro hne
      exact absurd (edge_eq_of_card_le (by omega) e g) hne
    rw [this]
    exact hw a (empty_subset _)

end Complete

end Core

/-! ### Graphical valuations -/

open PartialEFXAllocation in
/-- **EFX allocations exist for graphical valuations.** Let the goods be the edges of a graph
without loops or parallel edges whose vertices are the agents: each good $e$ has two distinct
endpoints, and no two goods have the same endpoints. Let each agent $i$ have a monotone valuation
$v_i : 2^E \to \mathbb{R}_{\ge 0}$ with $v_i(\emptyset) = 0$ for which every edge not incident to
$i$ is irrelevant: $v_i(S \cup \{e\}) = v_i(S)$ for all $S \subseteq E$ and every edge $e$ with
$i \notin e$. Then a complete EFX allocation exists: an allocation $X$ of all the goods with
$v_i(X_i) \ge v_i(X_j \setminus \{g\})$ for all agents $i, j$ and goods $g \in X_j$.

Here valuations are a `ValuationProfile`, allocations are `PartialAllocation`s, completeness is
`IsComplete` and EFX is `partialEFXPredicate`.

Source's version: Christodoulou, Fiat, Koutsoupias and Sgouritsa state this for the same graphs,
with monotone valuations $v_i : 2^E \to \mathbb{R}_+$ that need not vanish at the empty set. The normalization $v_i(\emptyset) = 0$, which changes no envy comparison, is introduced here.

Source: G. Christodoulou, A. Fiat, E. Koutsoupias and A. Sgouritsa, *Envy-freeness up to any good
allocations on graphs*, Mathematics of Operations Research (2026), doi:10.1287/moor.2025.0915;
*Fair allocation in graphs*, Proceedings of the 24th ACM Conference on Economics and Computation
(EC 2023); numbering of the authors' version *EFX Allocations on Graphs* of 15 March 2025 (the
version read),
<http://www.cs.ox.ac.uk/people/elias.koutsoupias/Personal/Papers/fair-allocations-on-graphs.pdf>:
§4, Theorem 3, Algorithms 1 and 2, Lemmas 4, 5, 9, 11, 12 and 13 and Claims 6–8 and 10
(pp. 6–13). -/
public theorem exists_isComplete_efx_of_graphical {ι γ : Type*} [Fintype ι] [Fintype γ]
    [DecidableEq γ] (ends : γ → Sym2 ι) (hloop : ∀ e, ¬ (ends e).IsDiag)
    (hpar : Function.Injective ends) (v : ValuationProfile ι γ)
    (hirr : ∀ i e S, i ∉ ends e → v.val i (insert e S) = v.val i S) :
    ∃ X : PartialAllocation ι γ, IsComplete X ∧ (partialEFXPredicate v X).val := by
  classical
  let toE : γ → Edge ι := fun e => ⟨ends e, hloop e⟩
  have htoE : Function.Injective toE := fun e e' h => hpar (congrArg Subtype.val h)
  let pre : Finset (Edge ι) → Finset γ := fun T => univ.filter fun e => toE e ∈ T
  let w : ι → Finset (Edge ι) → ℝ := fun i T => (v.val i (pre T) : ℝ)
  have hw : ∀ i, Monotone (w i) := fun i T T' h => by
    simp only [w]
    refine NNReal.coe_le_coe.2 (v.2.1 i fun x hx => ?_)
    simp only [pre, mem_filter, mem_univ, true_and] at hx ⊢
    exact h hx
  have hirr' : ∀ i (e : Edge ι) S, i ∉ e.1 → w i (insert e S) = w i S := fun i e S hie => by
    simp only [w]
    congr 1
    by_cases h : ∃ g, toE g = e
    · obtain ⟨g, rfl⟩ := h
      have : pre (insert (toE g) S) = insert g (pre S) := by
        ext x
        simp only [pre, mem_filter, mem_univ, true_and, mem_insert]
        constructor
        · rintro (h | h)
          · exact Or.inl (htoE h)
          · exact Or.inr h
        · rintro (rfl | h)
          · exact Or.inl rfl
          · exact Or.inr h
      rw [this]
      exact hirr i g _ hie
    · push Not at h
      have : pre (insert e S) = pre S := by
        ext x
        simp only [pre, mem_filter, mem_univ, true_and, mem_insert, h x, false_or]
      rw [this]
  obtain ⟨A, hA⟩ := exists_complete_efx hw hirr'
  let X : ι → Finset γ := fun i => univ.filter fun e => A (toE e) = i
  have hX : ∀ i, X i = pre (univ.filter fun e => A e = i) := fun i => by
    ext e
    simp [X, pre]
  refine ⟨⟨X, fun i j hij => Finset.disjoint_left.2 fun e hi hj => hij ?_⟩, ?_, ?_⟩
  · exact (mem_filter.1 hi).2.symm.trans (mem_filter.1 hj).2
  · simp only [IsComplete, unallocatedPool]
    ext e
    simp only [mem_sdiff, mem_univ, mem_biUnion, true_and, notMem_empty, iff_false, not_not]
    exact ⟨A (toE e), by simp [X]⟩
  · refine (partialEFXPredicate v _).property.2 fun i j g hg => ?_
    have hg' : toE g ∈ univ.filter fun e => A e = j := by
      simpa [X] using hg
    have h := hA i j (toE g) hg'
    have herase : pre ((univ.filter fun e => A e = j).erase (toE g)) = (X j).erase g := by
      ext x
      simp only [pre, X, mem_filter, mem_univ, true_and, mem_erase, ne_eq]
      exact ⟨fun h => ⟨fun hx => h.1 (hx ▸ rfl), h.2⟩, fun h => ⟨fun hx => h.1 (htoE hx), h.2⟩⟩
    simp only [w] at h
    rw [herase, ← hX] at h
    exact NNReal.coe_le_coe.1 h

/-! ### EFX orientations need not exist -/

section Orientation

open scoped NNReal

-- The source's Example 1 on the complete graph on four agents: the edges `{0, 1}` and `{2, 3}`
-- are heavy, of weight `3` for both endpoints, and the other four edges are light, of weight `1`.
private def k4Ends : Fin 6 → Sym2 (Fin 4) :=
  ![s(0, 1), s(2, 3), s(0, 2), s(0, 3), s(1, 2), s(1, 3)]

private def k4Weight : Fin 6 → ℝ≥0 := ![3, 3, 1, 1, 1, 1]

private noncomputable def k4Val (i : Fin 4) (S : Finset (Fin 6)) : ℝ≥0 :=
  ∑ e ∈ S.filter (fun e => i ∈ k4Ends e), k4Weight e

private noncomputable def k4Profile : PartialEFXAllocation.ValuationProfile (Fin 4) (Fin 6) :=
  ⟨k4Val, fun _ _ _ h => sum_le_sum_of_subset (filter_subset_filter _ h),
    fun i => by simp [k4Val]⟩

-- The heavy edge at an agent, and the light edges at it.
private def k4Heavy (i : Fin 4) : Fin 6 := if (i : ℕ) < 2 then 0 else 1

private def k4Light : Fin 4 → Finset (Fin 6) := ![{2, 3}, {4, 5}, {2, 4}, {3, 5}]

private theorem k4_incident : ∀ i e, i ∈ k4Ends e → e = k4Heavy i ∨ e ∈ k4Light i := by
  decide +kernel

private theorem k4_light_sum (i : Fin 4) : ∑ e ∈ k4Light i, k4Weight e = 2 := by
  fin_cases i <;> simp [k4Light, k4Weight] <;> norm_num

-- A set without the heavy edge at `i` is worth at most `2` to `i`.
private theorem k4Val_le (i : Fin 4) {S : Finset (Fin 6)} (h : k4Heavy i ∉ S) :
    k4Val i S ≤ 2 := by
  rw [← k4_light_sum i, k4Val]
  refine sum_le_sum_of_subset fun e he => ?_
  obtain ⟨heS, hie⟩ := mem_filter.1 he
  rcases k4_incident i e hie with rfl | hl
  · exact absurd heS h
  · exact hl

-- A set with a heavy edge at `i` is worth at least `3` to `i`.
private theorem k4Val_heavy {i : Fin 4} {h : Fin 6} (hi : i ∈ k4Ends h) (hw : k4Weight h = 3)
    {S : Finset (Fin 6)} (hS : h ∈ S) : 3 ≤ k4Val i S := by
  rw [k4Val, ← hw]
  exact single_le_sum (f := k4Weight) (fun _ _ => zero_le) (mem_filter.2 ⟨hS, hi⟩)

-- In an EFX orientation, an agent holding a heavy edge holds nothing else: the other endpoint
-- holds at most its two light edges, worth `2 < 3` to it.
private theorem k4_only_heavy (X : PartialEFXAllocation.PartialAllocation (Fin 4) (Fin 6))
    (hefx : ∀ a b, ∀ g ∈ X.val b, k4Val a ((X.val b).erase g) ≤ k4Val a (X.val a))
    {h : Fin 6} {a a' : Fin 4} (ha : h ∈ X.val a) (haa : a ≠ a') (ha' : a' ∈ k4Ends h)
    (hheavy : k4Heavy a' = h) (hw : k4Weight h = 3) : ∀ g ∈ X.val a, g = h := by
  intro g hg
  by_contra hgh
  have h1 := hefx a' a g hg
  have h2 : 3 ≤ k4Val a' ((X.val a).erase g) :=
    k4Val_heavy ha' hw (mem_erase.2 ⟨Ne.symm hgh, ha⟩)
  have h3 : k4Val a' (X.val a') ≤ 2 := k4Val_le a' fun h' => by
    rw [hheavy] at h'
    exact Finset.disjoint_left.1 (X.property haa) ha h'
  have : (3 : ℝ≥0) ≤ 2 := h2.trans (h1.trans h3)
  norm_num at this

open PartialEFXAllocation in
/-- **EFX orientations need not exist.** There are a graph without loops or parallel edges whose
vertices are four agents and whose six edges are the goods, and symmetric additive valuations
$v_i(S) = \sum_{e \in S,\ i \in e} w(e)$, for which every edge not incident to an agent is
irrelevant to it, such that no EFX orientation exists: no complete EFX allocation gives every edge
to one of its endpoints.

Here valuations are a `ValuationProfile`, allocations are `PartialAllocation`s, completeness is
`IsComplete` and EFX is `partialEFXPredicate`.

Source: G. Christodoulou, A. Fiat, E. Koutsoupias and A. Sgouritsa, *Envy-freeness up to any good
allocations on graphs*, Mathematics of Operations Research (2026), doi:10.1287/moor.2025.0915;
*Fair allocation in graphs*, Proceedings of the 24th ACM Conference on Economics and Computation
(EC 2023); numbering of the authors' version *EFX Allocations on Graphs* of 15 March 2025 (the
version read),
<http://www.cs.ox.ac.uk/people/elias.koutsoupias/Personal/Papers/fair-allocations-on-graphs.pdf>:
§3, Example 1 (p. 4). -/
public theorem exists_graphical_not_efx_orientation :
    ∃ (ends : Fin 6 → Sym2 (Fin 4)) (v : ValuationProfile (Fin 4) (Fin 6)) (w : Fin 6 → ℝ≥0),
      (∀ e, ¬ (ends e).IsDiag) ∧ Function.Injective ends ∧
      (∀ i S, v.val i S = ∑ e ∈ S.filter (fun e => i ∈ ends e), w e) ∧
      (∀ i e S, i ∉ ends e → v.val i (insert e S) = v.val i S) ∧
      ¬ ∃ X : PartialAllocation (Fin 4) (Fin 6), IsComplete X ∧
        (∀ i, ∀ e ∈ X.val i, i ∈ ends e) ∧ (partialEFXPredicate v X).val := by
  refine ⟨k4Ends, k4Profile, k4Weight, by decide +kernel, by decide +kernel, fun i S => rfl,
    fun i e S hie => ?_, ?_⟩
  · change k4Val i (insert e S) = k4Val i S
    simp only [k4Val, filter_insert, hie, ↓reduceIte]
  rintro ⟨X, hc, hor, hefx⟩
  have hefx' : ∀ a b, ∀ g ∈ X.val b, k4Val a ((X.val b).erase g) ≤ k4Val a (X.val a) :=
    fun a b g hg => (partialEFXPredicate k4Profile X).property.1 hefx a b g hg
  have hhold : ∀ e, ∃ i, e ∈ X.val i := fun e => by
    have h1 : e ∉ unallocatedPool X := by rw [hc]; exact notMem_empty e
    have h2 : e ∈ univ.biUnion X.val := by
      by_contra h
      exact h1 (by unfold unallocatedPool; exact mem_sdiff.2 ⟨mem_univ e, h⟩)
    obtain ⟨i, -, hi⟩ := mem_biUnion.1 h2
    exact ⟨i, hi⟩
  -- The holders `a` and `b` of the heavy edges, and the light edge between them.
  obtain ⟨a, ha⟩ := hhold 0
  obtain ⟨b, hb⟩ := hhold 1
  have hcases : ∀ a b : Fin 4, a ∈ k4Ends 0 → b ∈ k4Ends 1 →
      ∃ a' b' e, a' ∈ k4Ends 0 ∧ a ≠ a' ∧ k4Heavy a' = 0 ∧ b' ∈ k4Ends 1 ∧ b ≠ b' ∧
        k4Heavy b' = 1 ∧ k4Ends e = s(a, b) ∧ e ≠ 0 ∧ e ≠ 1 := by
    decide +kernel
  obtain ⟨a', b', e, ha'0, haa, hha, hb'1, hbb, hhb, he, he0, he1⟩ :=
    hcases a b (hor a 0 ha) (hor b 1 hb)
  have honlya := k4_only_heavy X hefx' ha haa ha'0 hha (by simp [k4Weight])
  have honlyb := k4_only_heavy X hefx' hb hbb hb'1 hhb (by simp [k4Weight])
  obtain ⟨c, hce⟩ := hhold e
  have hc' : c ∈ k4Ends e := hor c e hce
  rw [he, Sym2.mem_iff] at hc'
  rcases hc' with rfl | rfl
  · exact he0 (honlya e hce)
  · exact he1 (honlyb e hce)

end Orientation

end MathlibExt.GameTheory.FairDivision.EFXGraphicalValuations
