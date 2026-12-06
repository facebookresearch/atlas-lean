/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.UnitDiskIndependentSetDefs

namespace MetaMathlibExt.Complexity.NPComplete.UnitDiskIndependentSet

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.PlanarKMeans (RatCode RatCode.val point)
open MetaMathlibExt.Complexity.NPComplete.UnitDiskDominatingSet (unitDiskGraph)

/-- The point `(x, 0)` for a natural number `x`. -/
private abbrev pt (x : ℕ) : RatCode × RatCode := (((x, 0), 1), ((0, 0), 1))

/-- The points `(0, 0)`, `(1, 0)`, `(3, 0)`: only the first two are within distance `1`. -/
private abbrev pts : List (RatCode × RatCode) := [pt 0, pt 1, pt 3]

private theorem dist_pt (x y : ℕ) : dist (point (pt x)) (point (pt y)) = |(x : ℝ) - y| := by
  simp [point, RatCode.val, EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq,
    Real.sqrt_sq_eq_abs]

private theorem pts_adj (a b : Fin 3) :
    (unitDiskGraph pts).Adj a b ↔ a ≠ b ∧ a.val + b.val = 1 := by
  simp only [unitDiskGraph, SimpleGraph.fromRel_adj]
  fin_cases a <;> fin_cases b <;> simp [dist_pt, abs_le] <;> norm_num

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : UnitDiskIndependentSetInstance) :
    unitDiskIndependentSetDec (bitEncode i) = true ↔
      WellFormed i ∧ UnitDiskIndependentSetFeasible i := by
  simp [unitDiskIndependentSetDec, bitDecode_bitEncode]

/-- The points `(0, 0)` and `(3, 0)` are at distance `3`: accepted with the bound `2`. -/
example : unitDiskIndependentSetDec (bitEncode (pts, 2)) = true := by
  have hw : WellFormed (pts, 2) := by unfold WellFormed; norm_num [RatCode.val]
  have hf : UnitDiskIndependentSetFeasible (pts, 2) := by
    refine ⟨{0, 2}, by decide, ?_⟩
    intro x hx y hy hxy hadj
    obtain ⟨-, h⟩ := (pts_adj x y).1 hadj
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all
  simp [unitDiskIndependentSetDec, bitDecode_bitEncode, hw, hf]

/-- The points `(0, 0)` and `(1, 0)` are at distance `1`, so the three points are not
independent: with the bound `3` the instance is a well-formed no-instance. -/
example : unitDiskIndependentSetDec (bitEncode (pts, 3)) = false := by
  have hf : ¬ UnitDiskIndependentSetFeasible (pts, 3) := by
    rintro ⟨s, hs, hind⟩
    have h3 : s.card = Fintype.card (Fin 3) :=
      le_antisymm (Finset.card_le_univ s) (by simpa using hs)
    obtain rfl := Finset.eq_univ_of_card s h3
    exact @hind 0 (by simp) 1 (by simp) (by decide) ((pts_adj 0 1).2 (by decide))
  simp [unitDiskIndependentSetDec, bitDecode_bitEncode, hf]

/-- Points are compared by value: `(1, 1)` over `1` is the point `0` again, so the instance
repeats a point and is malformed. -/
example : ¬ WellFormed ([pt 0, (((1, 1), 1), ((0, 0), 1))], 1) := by
  unfold WellFormed; norm_num [RatCode.val]

/-- The bound must satisfy `1 ≤ K ≤ |P|`. -/
example : ¬ WellFormed (pts, 0) ∧ ¬ WellFormed (pts, 4) := by
  constructor <;> (unfold WellFormed; norm_num)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : unitDiskIndependentSetDec [true] = false := by
  have h : bitDecode (α := UnitDiskIndependentSetInstance) [true] = none := rfl
  simp [unitDiskIndependentSetDec, h]

end MetaMathlibExt.Complexity.NPComplete.UnitDiskIndependentSet
