/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PennyGraphDominatingSetDefs

namespace MetaMathlibExt.Complexity.NPComplete.PennyGraphDominatingSet

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.UnitDiskDominatingSet
open MetaMathlibExt.Complexity.NPComplete.PlanarKMeans (RatCode point)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : UnitDiskDominatingSetInstance) :
    pennyGraphDominatingSetDec (bitEncode i) = true ↔
      WellFormed i ∧ UnitDiskDominatingSetFeasible i := by
  simp [pennyGraphDominatingSetDec, bitDecode_bitEncode]

/-- Two points with the same second coordinate are at the distance of their first coordinates. -/
private theorem dist_x (a c z : RatCode) :
    dist (point (a, z)) (point (c, z)) = |(a.val : ℝ) - c.val| := by
  simp [point, EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.sqrt_sq_eq_abs]

/-- The point `(0, 0)`. -/
private abbrev o : RatCode × RatCode := (((0, 0), 1), ((0, 0), 1))

/-- The point `(1, 0)`. -/
private abbrev p1 : RatCode × RatCode := (((1, 0), 1), ((0, 0), 1))

/-- The point `(2, 0)`. -/
private abbrev p2 : RatCode × RatCode := (((2, 0), 1), ((0, 0), 1))

/-- The point `(1 / 2, 0)`. -/
private abbrev h : RatCode × RatCode := (((1, 0), 2), ((0, 0), 1))

/-- Pennies at `(0, 0)` and `(1, 0)` touch, so either one dominates both: accepted with
`K = 1`. -/
example : pennyGraphDominatingSetDec
    (bitEncode (([o, p1], 1) : UnitDiskDominatingSetInstance)) = true := by
  have hw : WellFormed (([o, p1], 1) : UnitDiskDominatingSetInstance) := by
    refine ⟨by unfold UnitDiskDominatingSet.WellFormed; norm_num [RatCode.val], ?_⟩
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | norm_num [dist_x, RatCode.val]
  have hf : UnitDiskDominatingSetFeasible (([o, p1], 1) : UnitDiskDominatingSetInstance) := by
    refine ⟨{0}, by decide, fun v => ?_⟩
    fin_cases v
    · exact Or.inl (by simp)
    · exact Or.inr ⟨0, by simp, by norm_num [unitDiskGraph, dist_x, RatCode.val]⟩
  simp [pennyGraphDominatingSetDec, bitDecode_bitEncode, hw, hf]

/-- Pennies at `(0, 0)` and `(2, 0)` are at distance `2`, so neither dominates the other and
one is not enough: the well-formed instance is rejected with `K = 1`. -/
example : WellFormed (([o, p2], 1) : UnitDiskDominatingSetInstance) ∧ pennyGraphDominatingSetDec
    (bitEncode (([o, p2], 1) : UnitDiskDominatingSetInstance)) = false := by
  have hw : WellFormed (([o, p2], 1) : UnitDiskDominatingSetInstance) := by
    refine ⟨by unfold UnitDiskDominatingSet.WellFormed; norm_num [RatCode.val], ?_⟩
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | norm_num [dist_x, RatCode.val]
  have hf : ¬ UnitDiskDominatingSetFeasible (([o, p2], 1) : UnitDiskDominatingSetInstance) := by
    rintro ⟨D, hD, hdom⟩
    have noAdj : ∀ u v : Fin 2, ¬ (unitDiskGraph [o, p2]).Adj u v := fun u v => by
      fin_cases u <;> fin_cases v <;> norm_num [unitDiskGraph, dist_x, RatCode.val]
    have h0 : (0 : Fin 2) ∈ D := by
      rcases hdom 0 with h | ⟨u, -, hu⟩
      · exact h
      · exact absurd hu (noAdj u 0)
    have h1 : (1 : Fin 2) ∈ D := by
      rcases hdom 1 with h | ⟨u, -, hu⟩
      · exact h
      · exact absurd hu (noAdj u 1)
    have : (Finset.univ : Finset (Fin 2)) ⊆ D := by
      intro x _
      fin_cases x <;> assumption
    have := (Finset.card_le_card this).trans hD
    simp at this
  exact ⟨hw, by simp [pennyGraphDominatingSetDec, bitDecode_bitEncode, hf]⟩

/-- Points `(0, 0)` and `(1 / 2, 0)` form a well-formed unit disk instance that one point
dominates, but they are closer than `1`, so they are not a penny graph: rejected. -/
example : UnitDiskDominatingSet.WellFormed (([o, h], 1) : UnitDiskDominatingSetInstance) ∧
    UnitDiskDominatingSetFeasible (([o, h], 1) : UnitDiskDominatingSetInstance) ∧
    pennyGraphDominatingSetDec (bitEncode (([o, h], 1) : UnitDiskDominatingSetInstance)) =
      false := by
  have hw : ¬ WellFormed (([o, h], 1) : UnitDiskDominatingSetInstance) := fun hw => by
    have := hw.2 0 1 (by decide)
    norm_num [dist_x, RatCode.val] at this
  refine ⟨by unfold UnitDiskDominatingSet.WellFormed; norm_num [RatCode.val],
    ⟨{0}, by decide, fun v => ?_⟩, by simp [pennyGraphDominatingSetDec, bitDecode_bitEncode, hw]⟩
  fin_cases v
  · exact Or.inl (by simp)
  · exact Or.inr ⟨0, by simp, by norm_num [unitDiskGraph, dist_x, RatCode.val]⟩

/-- The bound must satisfy `1 ≤ K`: a single point with `K = 0` is malformed. -/
example : ¬ WellFormed (([o], 0) : UnitDiskDominatingSetInstance) := fun hw =>
  absurd hw.1.2.2.1 (by decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : pennyGraphDominatingSetDec [true] = false := by
  have h : bitDecode (α := UnitDiskDominatingSetInstance) [true] = none := rfl
  simp [pennyGraphDominatingSetDec, h]

end MetaMathlibExt.Complexity.NPComplete.PennyGraphDominatingSet
