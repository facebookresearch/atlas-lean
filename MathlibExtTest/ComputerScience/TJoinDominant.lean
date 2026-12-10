/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ComputerScience.TJoinDominant

/-!
# Tests for `tJoin_mem_dominant`

A three-vertex path with a doubled edge: the odd-degree vertices are `{1, 2}`, and the
`T`-odd cuts `{2}` and `{1}` meet the join in three and one occurrences respectively.
-/

namespace MathlibExtTest.ComputerScience.TJoinDominant

open SimpleGraph (EdgeIndexedMultigraph)
open MathlibExt.Combinatorics.Optimization.TJoin
open MathlibExt.Combinatorics.Optimization.ConstrainedForest (cutEdges)

/-- The path `0 — 2 — 1` on `Fin 3`, edges indexed by `Fin 2`. -/
def M : EdgeIndexedMultigraph (Fin 3) (Fin 2) where
  ends e := if e = 0 then s(0, 2) else s(2, 1)
  loopless := by decide

/-- The odd-degree vertices of `J` below. -/
def T : Finset (Fin 3) := {1, 2}

/-- A `{1, 2}`-join using the first edge twice. -/
def J : Multiset (Fin 2) := {0, 1, 0}

/-- Occurrence counts agree with the filtered multiset (as in the main module). -/
private theorem coe_card_eq (p : Fin 2 → Prop) [DecidablePred p] :
    (Finset.univ.filter (p ∘ fun e' : ↥J => (e' : Fin 2))).card = (J.filter p).card := by
  have hmap : Finset.univ.val.map (fun e' : ↥J => (e' : Fin 2)) = J := by simp
  have h1 : J.filter p
      = ((Finset.univ.filter (p ∘ fun e' : ↥J => (e' : Fin 2))).val.map
        fun e' : ↥J => (e' : Fin 2)) := by
    rw [Finset.filter_val]
    conv_lhs => rw [← hmap]
    exact Multiset.filter_map p (fun e' : ↥J => (e' : Fin 2)) Finset.univ.val
  rw [h1, Multiset.card_map, Finset.card_def]

/-- Degrees in `multisetGraph M J` as filtered-multiset cards. -/
private theorem degree_eq_filter_card (v : Fin 3) :
    (multisetGraph M J).degree v = (J.filter (fun e => v ∈ M.ends e)).card := by
  classical
  have h1 : (Finset.univ.filter fun e' : ↥J => (multisetGraph M J).Inc v e')
      = Finset.univ.filter fun e' : ↥J => v ∈ (multisetGraph M J).ends e' :=
    Finset.filter_congr fun e' _ => Iff.rfl
  rw [← (multisetGraph M J).filter_inc_card v, h1]
  have h2 : (Finset.univ.filter fun e' : ↥J => v ∈ (multisetGraph M J).ends e')
      = Finset.univ.filter ((fun e => v ∈ M.ends e) ∘ fun e' : ↥J => (e' : Fin 2)) :=
    Finset.filter_congr fun e' _ => Iff.rfl
  rw [h2]
  exact coe_card_eq _

/-- `T` has even cardinality. -/
theorem hTcard : Even T.card := by decide

/-- `J` is a `T`-join: the degrees are `2`, `1`, `3`. -/
theorem hJjoin : IsTJoin M T J := by
  have d0 : (multisetGraph M J).degree 0 = 2 := by rw [degree_eq_filter_card]; decide
  have d1 : (multisetGraph M J).degree 1 = 1 := by rw [degree_eq_filter_card]; decide
  have d2 : (multisetGraph M J).degree 2 = 3 := by rw [degree_eq_filter_card]; decide
  have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  unfold IsTJoin oddDegreeVertices
  rw [huniv]
  simp only [Finset.filter_insert, Finset.filter_singleton]
  rw [d0, d1, d2]
  decide

/-- The cut `{2}` is `T`-odd. -/
theorem hS_two : IsTOdd T {2} := by unfold IsTOdd; decide

/-- The cut `{1}` is `T`-odd. -/
theorem hS_one : IsTOdd T {1} := by unfold IsTOdd; decide

/-- The `T`-odd cut `{2}` meets `J` in an odd number of occurrences. -/
theorem cross_singleton_two : Odd (J.filter fun e =>
    M.ends e ∈ cutEdges M.underlying {2}).card :=
  (tJoin_mem_dominant M T hTcard J hJjoin).1 {2} hS_two

/-- The `T`-odd cut `{1}` meets `J` in an odd number of occurrences. -/
theorem cross_singleton_one : Odd (J.filter fun e =>
    M.ends e ∈ cutEdges M.underlying {1}).card :=
  (tJoin_mem_dominant M T hTcard J hJjoin).1 {1} hS_one

/-- The multiplicity vector of `J` lies in the dominant. -/
theorem mem_dominant : multiplicityVector J ∈ dominant M T :=
  (tJoin_mem_dominant M T hTcard J hJjoin).2

/-- The `T`-odd cut `{2}` has weight at least one. -/
theorem weight_singleton_two : 1 ≤ ∑ e : Fin 2, if M.ends e ∈ cutEdges M.underlying {2}
    then multiplicityVector J e else 0 := by
  have h : (∀ e : Fin 2, 0 ≤ multiplicityVector J e) ∧
      (∀ S : Finset (Fin 3), IsTOdd T S →
        1 ≤ ∑ e : Fin 2, if M.ends e ∈ cutEdges M.underlying S then multiplicityVector J e
          else 0) := mem_dominant
  exact h.2 {2} hS_two

/-- Multiplicities are nonnegative. -/
theorem mult_nonneg_zero : 0 ≤ multiplicityVector J 0 := by
  have h : (∀ e : Fin 2, 0 ≤ multiplicityVector J e) ∧
      (∀ S : Finset (Fin 3), IsTOdd T S →
        1 ≤ ∑ e : Fin 2, if M.ends e ∈ cutEdges M.underlying S then multiplicityVector J e
          else 0) := mem_dominant
  exact h.1 0

end MathlibExtTest.ComputerScience.TJoinDominant
