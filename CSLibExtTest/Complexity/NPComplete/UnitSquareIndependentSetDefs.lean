/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.UnitSquareIndependentSetDefs

namespace MetaMathlibExt.Complexity.NPComplete.UnitSquareIndependentSet

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.PlanarKMeans (RatCode RatCode.val)

/-- The center `(x, y)` for natural numbers `x`, `y`. -/
private abbrev pt (x y : ℕ) : RatCode × RatCode := (((x, 0), 1), ((y, 0), 1))

/-- The centers `(0, 0)`, `(1, 1)`, `(3, 0)`: the first two squares touch at a corner. -/
private abbrev pts : List (RatCode × RatCode) := [pt 0 0, pt 1 1, pt 3 0]

private theorem pts_adj (a b : Fin 3) :
    (unitSquareGraph pts).Adj a b ↔ a ≠ b ∧ a.val + b.val = 1 := by
  simp only [unitSquareGraph, SimpleGraph.fromRel_adj]
  fin_cases a <;> fin_cases b <;> norm_num [RatCode.val, abs_le]

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : UnitSquareIndependentSetInstance) :
    unitSquareIndependentSetDec (bitEncode i) = true ↔
      WellFormed i ∧ UnitSquareIndependentSetFeasible i := by
  simp [unitSquareIndependentSetDec, bitDecode_bitEncode]

/-- The squares centered at `(0, 0)` and `(3, 0)` are disjoint: accepted with the bound `2`. -/
example : unitSquareIndependentSetDec (bitEncode (pts, 2)) = true := by
  have hw : WellFormed (pts, 2) := by unfold WellFormed; norm_num [RatCode.val]
  have hf : UnitSquareIndependentSetFeasible (pts, 2) := by
    refine ⟨{0, 2}, by decide, ?_⟩
    intro x hx y hy hxy hadj
    obtain ⟨-, h⟩ := (pts_adj x y).1 hadj
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all
  simp [unitSquareIndependentSetDec, bitDecode_bitEncode, hw, hf]

/-- Closed squares that share only a corner intersect: the squares centered at `(0, 0)` and
`(1, 1)` are adjacent, so with the bound `3` the instance is a well-formed no-instance. -/
example : unitSquareIndependentSetDec (bitEncode (pts, 3)) = false := by
  have hf : ¬ UnitSquareIndependentSetFeasible (pts, 3) := by
    rintro ⟨s, hs, hind⟩
    have h3 : s.card = Fintype.card (Fin 3) :=
      le_antisymm (Finset.card_le_univ s) (by simpa using hs)
    obtain rfl := Finset.eq_univ_of_card s h3
    exact @hind 0 (by simp) 1 (by simp) (by decide) ((pts_adj 0 1).2 (by decide))
  simp [unitSquareIndependentSetDec, bitDecode_bitEncode, hf]

/-- Centers are compared by value: `(1, 1)` over `1` is `0`, so the instance repeats a center
and is malformed. -/
example : ¬ WellFormed ([pt 0 0, (((1, 1), 1), ((0, 0), 1))], 1) := by
  unfold WellFormed; norm_num [RatCode.val]

/-- A denominator must be positive. -/
example : ¬ WellFormed ([(((0, 0), 1), ((0, 0), 0))], 1) := by
  unfold WellFormed; norm_num

/-- The bound must satisfy `1 ≤ K ≤ n`. -/
example : ¬ WellFormed (pts, 0) ∧ ¬ WellFormed (pts, 4) := by
  constructor <;> (unfold WellFormed; norm_num)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : unitSquareIndependentSetDec [true] = false := by
  have h : bitDecode (α := UnitSquareIndependentSetInstance) [true] = none := rfl
  simp [unitSquareIndependentSetDec, h]

end MetaMathlibExt.Complexity.NPComplete.UnitSquareIndependentSet
