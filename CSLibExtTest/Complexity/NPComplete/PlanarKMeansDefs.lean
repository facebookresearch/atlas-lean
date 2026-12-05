/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PlanarKMeansDefs

namespace MetaMathlibExt.Complexity.NPComplete.PlanarKMeans

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : PlanarKMeansInstance) :
    planarKMeansDec (bitEncode i) = true ↔ WellFormed i ∧ PlanarKMeansFeasible i := by
  simp [planarKMeansDec, bitDecode_bitEncode]

/-- The squared distance from an instance point to a center, coordinate by coordinate. -/
private theorem sq_dist_point (p : RatCode × RatCode) (c : EuclideanSpace ℝ (Fin 2)) :
    dist (point p) c ^ 2 = ((p.1.val : ℝ) - c 0) ^ 2 + ((p.2.val : ℝ) - c 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp [point, Fin.sum_univ_two, Real.dist_eq, sq_abs]

/-- A rational code reads the difference of its numerator parts over its denominator. -/
example : RatCode.val ((1, 3), 2) = -1 ∧ RatCode.val ((5, 0), 0) = 0 := by
  norm_num [RatCode.val]

/-- The point `(0, 0)`. -/
private abbrev o : RatCode × RatCode := (((0, 0), 1), ((0, 0), 1))

/-- The point `(2, 0)`. -/
private abbrev p2 : RatCode × RatCode := (((2, 0), 1), ((0, 0), 1))

/-- The points `(0, 0)` and `(2, 0)` with one center: the midpoint costs `1 + 1 = 2`, so the
bound `2` is accepted. -/
example : planarKMeansDec (bitEncode (([o, p2], 1, ((2, 0), 1)) : PlanarKMeansInstance)) =
    true := by
  have hw : WellFormed (([o, p2], 1, ((2, 0), 1)) : PlanarKMeansInstance) := by
    unfold WellFormed; decide
  have hf : PlanarKMeansFeasible (([o, p2], 1, ((2, 0), 1)) : PlanarKMeansInstance) :=
    ⟨fun _ => !₂[1, 0], by simp [sq_dist_point, RatCode.val]; norm_num⟩
  simp [planarKMeansDec, bitDecode_bitEncode, hw, hf]

/-- One center for `(0, 0)` and `(2, 0)` costs at least `2`, so the bound `1` is rejected. -/
example : WellFormed (([o, p2], 1, ((1, 0), 1)) : PlanarKMeansInstance) ∧
    planarKMeansDec (bitEncode (([o, p2], 1, ((1, 0), 1)) : PlanarKMeansInstance)) = false := by
  have hf : ¬ PlanarKMeansFeasible (([o, p2], 1, ((1, 0), 1)) : PlanarKMeansInstance) := by
    rintro ⟨c, hc⟩
    simp [sq_dist_point, RatCode.val] at hc
    nlinarith [sq_nonneg (c 0 0 - 1), sq_nonneg (c 0 1)]
  exact ⟨by unfold WellFormed; decide, by simp [planarKMeansDec, bitDecode_bitEncode, hf]⟩

/-- The sum runs over the input list, so a repeated point counts twice: with `(0, 0)` listed
twice and `(2, 0)` once, one center costs at least `8 / 3`, and the bound `2` that the two
distinct points meet is rejected. -/
example : WellFormed (([o, o, p2], 1, ((2, 0), 1)) : PlanarKMeansInstance) ∧
    planarKMeansDec (bitEncode (([o, o, p2], 1, ((2, 0), 1)) : PlanarKMeansInstance)) =
      false := by
  have hf : ¬ PlanarKMeansFeasible (([o, o, p2], 1, ((2, 0), 1)) : PlanarKMeansInstance) := by
    rintro ⟨c, hc⟩
    simp [sq_dist_point, RatCode.val] at hc
    nlinarith [sq_nonneg (c 0 0 - 2 / 3), sq_nonneg (c 0 1)]
  exact ⟨by unfold WellFormed; decide, by simp [planarKMeansDec, bitDecode_bitEncode, hf]⟩

/-- With no centers each infimum is over the empty index set, which is `0` in `ℝ`, so every
bound is met; `1 ≤ k` makes the instance malformed. -/
example : PlanarKMeansFeasible (([o, p2], 0, ((0, 0), 1)) : PlanarKMeansInstance) ∧
    planarKMeansDec (bitEncode (([o, p2], 0, ((0, 0), 1)) : PlanarKMeansInstance)) = false := by
  have hw : ¬ WellFormed (([o, p2], 0, ((0, 0), 1)) : PlanarKMeansInstance) := by
    unfold WellFormed; decide
  exact ⟨⟨Fin.elim0, by simp [RatCode.val]⟩, by simp [planarKMeansDec, bitDecode_bitEncode, hw]⟩

/-- A point with denominator `0` reads as the origin, where one center costs nothing; the
positive denominator condition rejects it. -/
example : PlanarKMeansFeasible (([(((0, 0), 0), ((0, 0), 1))], 1, ((0, 0), 1)) :
      PlanarKMeansInstance) ∧
    planarKMeansDec (bitEncode (([(((0, 0), 0), ((0, 0), 1))], 1, ((0, 0), 1)) :
      PlanarKMeansInstance)) = false := by
  have hw : ¬ WellFormed (([(((0, 0), 0), ((0, 0), 1))], 1, ((0, 0), 1)) :
      PlanarKMeansInstance) := by
    unfold WellFormed; decide
  exact ⟨⟨fun _ => point (((0, 0), 0), ((0, 0), 1)), by simp [RatCode.val]⟩,
    by simp [planarKMeansDec, bitDecode_bitEncode, hw]⟩

/-- A bound with denominator `0` reads as `0`, met by a center on the only point; the positive
denominator condition rejects it. -/
example : PlanarKMeansFeasible (([o], 1, ((0, 0), 0)) : PlanarKMeansInstance) ∧
    planarKMeansDec (bitEncode (([o], 1, ((0, 0), 0)) : PlanarKMeansInstance)) = false := by
  have hw : ¬ WellFormed (([o], 1, ((0, 0), 0)) : PlanarKMeansInstance) := by
    unfold WellFormed; decide
  exact ⟨⟨fun _ => point o, by simp [RatCode.val]⟩,
    by simp [planarKMeansDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : planarKMeansDec [true] = false := by
  have h : bitDecode (α := PlanarKMeansInstance) [true] = none := rfl
  simp [planarKMeansDec, h]

end MetaMathlibExt.Complexity.NPComplete.PlanarKMeans
