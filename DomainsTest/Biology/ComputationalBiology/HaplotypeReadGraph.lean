/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.ComputationalBiology.HaplotypeReadGraph
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fin.VecNotation

/-!
# Tests for the read graph and minimal explaining haplotypes

Concrete checks, each unfolding the definitions directly, on the reads (alphabet `ℕ`, haplotype
length `3`)

* `ra = ⟨0, [1, 2]⟩`, `rb = ⟨1, [2, 3]⟩`, `rc = ⟨0, [4, 2]⟩`, `rd = ⟨1, [2]⟩`,
* `re = ⟨1, [5]⟩`.

In `R1 = {ra, rb, rc, rd}` the read `rd` is redundant, the read graph has the paths
`source → ra → rb → sink` and `source → rc → rb → sink`, the haplotypes `123` and `423` are
completely consistent, and a smallest explaining set has two haplotypes. The read `re` agrees
with no read starting before it.
-/

@[expose] public section

namespace HaplotypeReadGraphTest

open Digraph Domains.Biology.ComputationalBiology.HaplotypeReadGraph
open Domains.Biology.ComputationalBiology.HaplotypeReadGraph.AlignedRead

/-- The read `12` at position `0`. -/
def ra : AlignedRead ℕ := ⟨0, [1, 2]⟩
/-- The read `23` at position `1`. -/
def rb : AlignedRead ℕ := ⟨1, [2, 3]⟩
/-- The read `42` at position `0`. -/
def rc : AlignedRead ℕ := ⟨0, [4, 2]⟩
/-- The read `2` at position `1`. -/
def rd : AlignedRead ℕ := ⟨1, [2]⟩
/-- The read `5` at position `1`. -/
def re : AlignedRead ℕ := ⟨1, [5]⟩
/-- The read set `{ra, rb, rc, rd}`. -/
def R1 : Finset (AlignedRead ℕ) := {ra, rb, rc, rd}

/-! ### Reads -/

example : ra.start = 0 ∧ ra.seq = [1, 2] := ⟨rfl, rfl⟩
example : ra ≠ rc := by decide

example : ra.stop = 2 ∧ rb.stop = 3 ∧ rd.stop = 2 := ⟨rfl, rfl, rfl⟩

example : ra.letterAt 0 = some 1 ∧ ra.letterAt 1 = some 2 ∧ ra.letterAt 2 = none ∧
    rb.letterAt 0 = none ∧ rb.letterAt 2 = some 3 := by decide

example : ra.Overlaps rb := by decide
example : ¬ ra.Overlaps ⟨2, [3]⟩ := by decide
example : ¬ (⟨0, [1]⟩ : AlignedRead ℕ).Overlaps ⟨1, [1]⟩ := by decide

example : ra.AgreesWith rb := by decide
example : rb.AgreesWith ra := by decide
example : ¬ ra.AgreesWith rc := by decide
example : ¬ re.AgreesWith ra := by decide
/-- Reads that do not overlap agree vacuously. -/
example : ra.AgreesWith ⟨2, [9]⟩ := by decide

example : ra.Precedes rb := by decide
example : rc.Precedes rb := by decide
example : ¬ rb.Precedes ra := by decide
example : ¬ ra.Precedes rc := by decide
example : ¬ ra.Precedes re := by decide
example : ¬ ra.Precedes ⟨2, [3]⟩ := by decide

example : rd.IsRedundantIn R1 := by decide
example : ¬ ra.IsRedundantIn R1 := by decide
example : ¬ rb.IsRedundantIn R1 := by decide
/-- A read is never redundant because of itself. -/
example : ¬ rd.IsRedundantIn {rd} := by decide
/-- A covering read that disagrees does not make a read redundant. -/
example : ¬ re.IsRedundantIn {ra, rb, re} := by decide

example : irredundantReads R1 = {ra, rb, rc} := by decide
example : irredundantReads ({ra, rd} : Finset (AlignedRead ℕ)) = {ra} := by decide

example : IsValidReadSet 3 R1 := by decide
example : ¬ IsValidReadSet 2 R1 := by decide
example : ¬ IsValidReadSet 3 ({⟨0, []⟩} : Finset (AlignedRead ℕ)) := by decide

/-! ### The read graph -/

/-- `ra` as an irredundant read of `R1`. -/
def va : IrredundantRead R1 := ⟨ra, by decide⟩
/-- `rb` as an irredundant read of `R1`. -/
def vb : IrredundantRead R1 := ⟨rb, by decide⟩
/-- `rc` as an irredundant read of `R1`. -/
def vc : IrredundantRead R1 := ⟨rc, by decide⟩

example : Fintype.card (IrredundantRead R1) = 3 := by
  rw [Fintype.card_coe]
  decide

example : Fintype.card (ReadVertex (Fin 2)) = 4 := by decide
example : (Finset.univ : Finset (ReadVertex (Fin 1))) = {.source, .read 0, .sink} := by decide

example : (precedenceGraph R1).Adj va vb := by
  change ra.Precedes rb
  decide
example : ¬ (precedenceGraph R1).Adj vb va := by
  change ¬ rb.Precedes ra
  decide
example : ¬ (precedenceGraph R1).Adj va vc := by
  change ¬ ra.Precedes rc
  decide

theorem start_lt_of_transGen {x y : IrredundantRead R1}
    (h : Relation.TransGen (precedenceGraph R1).Adj x y) : x.1.start < y.1.start := by
  induction h with
  | single h => exact h.1
  | tail _ h ih => exact ih.trans h.1

theorem adj_va_vb : (readGraph R1 3).Adj (.read va) (.read vb) := by
  refine ⟨by change ra.Precedes rb; decide, ?_⟩
  rintro ⟨x, h1, h2⟩
  have e1 := start_lt_of_transGen h1
  have e2 := start_lt_of_transGen h2
  change 0 < x.1.start at e1
  change x.1.start < 1 at e2
  omega

theorem adj_vc_vb : (readGraph R1 3).Adj (.read vc) (.read vb) := by
  refine ⟨by change rc.Precedes rb; decide, ?_⟩
  rintro ⟨x, h1, h2⟩
  have e1 := start_lt_of_transGen h1
  have e2 := start_lt_of_transGen h2
  change 0 < x.1.start at e1
  change x.1.start < 1 at e2
  omega

example : (readGraph R1 3).Adj .source (.read va) := (rfl : ra.start = 0)
example : ¬ (readGraph R1 3).Adj .source (.read vb) := by
  intro h
  change rb.start = 0 at h
  exact absurd h (by decide)
example : (readGraph R1 3).Adj (.read vb) .sink := (rfl : rb.stop = 3)
example : ¬ (readGraph R1 3).Adj (.read va) .sink := by
  intro h
  change ra.stop = 3 at h
  exact absurd h (by decide)
example : ¬ (readGraph R1 3).Adj (.read vb) (.read va) := by
  intro h
  have h1 : rb.Precedes ra := h.1
  exact absurd h1 (by decide)
example : ¬ (readGraph R1 3).Adj .source .sink := fun h => h
example : ¬ (readGraph R1 3).Adj (.read va) .source := fun h => h
/-- The read graph uses the haplotype length for the sink arcs. -/
example : ¬ (readGraph R1 4).Adj (.read vb) .sink := by
  intro h
  change rb.stop = 4 at h
  exact absurd h (by decide)

/-- In the read graph of `R1`, walks between read vertices increase the start position. -/
theorem start_lt_of_readGraph {x y : ReadVertex (IrredundantRead R1)}
    (h : Relation.TransGen (readGraph R1 3).Adj x y) :
    ∀ u v, x = .read u → y = .read v → u.1.start < v.1.start := by
  induction h with
  | single hxy =>
    intro u v hu hv
    subst hu hv
    exact hxy.1.1
  | @tail z w hxz hzw ih =>
    intro u v hu hv
    subst hu hv
    cases z with
    | source =>
      exfalso
      cases hxz with
      | single h => exact h
      | @tail b _ _ h => cases b <;> exact h
    | sink => exact absurd hzw (fun h => h)
    | read c => exact (ih u c rfl rfl).trans hzw.1.1

/-! ### Haplotypes -/

/-- The haplotype `123`. -/
def h123 : Fin 3 → ℕ := ![1, 2, 3]
/-- The haplotype `423`. -/
def h423 : Fin 3 → ℕ := ![4, 2, 3]

example : ContainsRead h123 ra ∧ ContainsRead h123 rb ∧ ContainsRead h123 rd := by decide
example : ¬ ContainsRead h123 rc := by decide
example : ContainsRead h423 rc ∧ ¬ ContainsRead h423 ra := by decide
/-- Containment is checked at the aligned position: `2` occurs in `123` but not at position
`0`. -/
example : ¬ ContainsRead h123 ⟨0, [2]⟩ := by decide

theorem consistent_h123 : IsCompletelyConsistent R1 3 h123 := by
  refine ⟨[.source, .read va, .read vb, .sink], ⟨⟨?_, rfl, rfl⟩, by decide⟩, ?_⟩
  · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨(rfl : ra.start = 0), adj_va_vb, (rfl : rb.stop = 3)⟩
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, reduceCtorEq, false_or, or_false,
      ReadVertex.read.injEq] at hr
    rcases hr with rfl | rfl
    · change ContainsRead h123 ra
      decide
    · change ContainsRead h123 rb
      decide

theorem consistent_h423 : IsCompletelyConsistent R1 3 h423 := by
  refine ⟨[.source, .read vc, .read vb, .sink], ⟨⟨?_, rfl, rfl⟩, by decide⟩, ?_⟩
  · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨(rfl : rc.start = 0), adj_vc_vb, (rfl : rb.stop = 3)⟩
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, reduceCtorEq, false_or, or_false,
      ReadVertex.read.injEq] at hr
    rcases hr with rfl | rfl
    · change ContainsRead h423 rc
      decide
    · change ContainsRead h423 rb
      decide

/-- A haplotype disagreeing with both reads that start at position `0` is not completely
consistent: every path from the source begins with such a read. -/
example : ¬ IsCompletelyConsistent R1 3 ![9, 9, 9] := by
  rintro ⟨p, ⟨⟨hch, hh, hl⟩, -⟩, hc⟩
  rcases p with _ | ⟨x, rest⟩
  · simp at hh
  · simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    rcases rest with _ | ⟨v, rest⟩
    · simp at hl
    · rw [List.isChain_cons_cons] at hch
      cases v with
      | source => exact hch.1
      | sink => exact hch.1
      | read r =>
        have hstart : r.1.start = 0 := hch.1
        have hcr := hc r (by simp)
        obtain ⟨r, hr⟩ := r
        have hr' : r = ra ∨ r = rb ∨ r = rc := by
          have : r ∈ ({ra, rb, rc} : Finset (AlignedRead ℕ)) := by
            rw [show ({ra, rb, rc} : Finset (AlignedRead ℕ)) = irredundantReads R1 by decide]
            exact hr
          simpa using this
        rcases hr' with rfl | rfl | rfl
        · exact absurd hcr (by change ¬ ContainsRead ![9, 9, 9] ra; decide)
        · exact absurd hstart (by change ¬ rb.start = 0; decide)
        · exact absurd hcr (by change ¬ ContainsRead ![9, 9, 9] rc; decide)

example : IsExplainingSet ({h123, h423} : Set (Fin 3 → ℕ)) R1 := by
  intro r hr
  simp only [R1, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact ⟨h123, Or.inl rfl, by decide⟩
  · exact ⟨h123, Or.inl rfl, by decide⟩
  · exact ⟨h423, Or.inr rfl, by decide⟩
  · exact ⟨h423, Or.inr rfl, by decide⟩

example : ¬ IsExplainingSet ({h123} : Set (Fin 3 → ℕ)) R1 := by
  intro h
  obtain ⟨g, hg, hc⟩ := h rc (by decide)
  rw [Set.mem_singleton_iff] at hg
  subst hg
  exact absurd hc (by decide)

/-- A smallest explaining set of completely consistent haplotypes for `R1` has two haplotypes. -/
example : minExplainingSetSize R1 3 = 2 := by
  classical
  apply le_antisymm
  · refine Nat.sInf_le ⟨{h123, h423}, ?_, ?_, by decide⟩
    · intro h hh
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with rfl | rfl
      · exact consistent_h123
      · exact consistent_h423
    · intro r hr
      simp only [R1, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact ⟨h123, by simp, by decide⟩
      · exact ⟨h123, by simp, by decide⟩
      · exact ⟨h423, by simp, by decide⟩
      · exact ⟨h423, by simp, by decide⟩
  · rw [minExplainingSetSize]
    apply le_csInf
    · exact ⟨_, ⟨{h123, h423}, fun h hh => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hh
        rcases hh with rfl | rfl
        · exact consistent_h123
        · exact consistent_h423, fun r hr => by
        simp only [R1, Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact ⟨h123, by simp, by decide⟩
        · exact ⟨h123, by simp, by decide⟩
        · exact ⟨h423, by simp, by decide⟩
        · exact ⟨h423, by simp, by decide⟩, rfl⟩⟩
    rintro k ⟨H, -, hex, rfl⟩
    by_contra hlt
    have hle : H.card ≤ 1 := by omega
    obtain ⟨g, hg, hga⟩ := hex ra (by decide)
    obtain ⟨g', hg', hgc⟩ := hex rc (by decide)
    have hgg : g = g' := Finset.card_le_one.mp hle g hg g' hg'
    subst hgg
    have e1 := hga 0 (by decide)
    have e2 := hgc 0 (by decide)
    have e3 : ra.letterAt ((0 : Fin 3) : ℕ) = rc.letterAt ((0 : Fin 3) : ℕ) := e1.trans e2.symm
    exact absurd e3 (by decide)

/-! ### Path relation between reads -/

example : (readReachability R1 3).Adj va vb := Relation.TransGen.single adj_va_vb

example : ¬ (readReachability R1 3).Adj vb va := fun h =>
  absurd (start_lt_of_readGraph h vb va rfl rfl) (by decide)

/-- Reads starting at the same position are not joined by a path. -/
example : ¬ (readReachability R1 3).Adj va vc := fun h =>
  absurd (start_lt_of_readGraph h va vc rfl rfl) (by decide)

end HaplotypeReadGraphTest
