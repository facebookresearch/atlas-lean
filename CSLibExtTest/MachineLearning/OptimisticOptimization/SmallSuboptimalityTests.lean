/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.OptimisticOptimization.SmallSuboptimality
import CSLibExtTest.MachineLearning.OptimisticOptimization.ShrinkingRegionsTests

/-!
# Tests for the regions of small suboptimality

The closed dyadic tree of coverings of `[0, 1]`, which shrinks geometrically for `|x - y|` with
`ν₁ = 2`, `ρ = 1/2` and `ν₂ = 1/2`, and the reward `x` at the arm `x`: its mean-payoff function
`f(x) = x` is weakly Lipschitz for `|x - y|`, and `f* = 1`. The supremum of `f` on the region
`(h, i)` is `(i + 1) / 2^h`.

* `c = 0`: the region `(2, 3) = [3/4, 1]` has suboptimality `0`, so `f ≥ 1 - 2 (1/2)^2 = 1/2` there.
* `c = 1/2`: the region `(3, 6) = [3/4, 7/8]` has suboptimality `1/8 = (1/2) · 2 (1/2)^3`, so
  `f ≥ 1 - (3/2) · 2 (1/2)^3 = 5/8` there.
* `c = 2`, where `max{2c, c + 1} = 2c`: the region `(4, 12) = [3/4, 13/16]` has suboptimality
  `3/16 ≤ 2 · 2 (1/2)^4`, so `f ≥ 1 - 4 · 2 (1/2)^4 = 1/2` there.
-/

namespace CSLibExtTest.MachineLearning.OptimisticOptimization

open Set MeasureTheory unitInterval Cslib.MachineLearning.OptimisticOptimization

/-- The reward `x` at the arm `x` of `[0, 1]`. -/
noncomputable def identityLaws : Icc (0 : ℝ) 1 → Measure I := fun x ↦ Measure.dirac ⟨x, x.2⟩

instance (x : Icc (0 : ℝ) 1) : IsProbabilityMeasure (identityLaws x) := by
  unfold identityLaws
  infer_instance

theorem meanPayoff_identityLaws (x : Icc (0 : ℝ) 1) : meanPayoff identityLaws x = x := by
  simp [meanPayoff, identityLaws]

/-- The mean-payoff function `x ↦ x` is weakly Lipschitz for `|x - y|`. -/
theorem identityLaws_isWeaklyLipschitz : IsWeaklyLipschitz identityLaws closedAbsDist :=
  IsWeaklyLipschitz.of_abs_sub_le fun x y ↦ by
    rw [meanPayoff_identityLaws, meanPayoff_identityLaws, closedAbsDist_apply]

theorem bestMeanPayoff_identityLaws : bestMeanPayoff identityLaws = 1 :=
  le_antisymm (ciSup_le fun x ↦ meanPayoff_le_one _ x)
    (by simpa [meanPayoff_identityLaws] using
      meanPayoff_le_bestMeanPayoff identityLaws (⟨1, by norm_num, le_rfl⟩ : Icc (0 : ℝ) 1))

/-- The supremum of `f(x) = x` on the closed dyadic region `(h, i)` is `(i + 1) / 2^h`. -/
theorem iSup_region_meanPayoff_identityLaws (h : ℕ) (i : Fin (2 ^ h)) :
    ⨆ x : closedDyadicTree.region h i, meanPayoff identityLaws x = (i + 1) / 2 ^ h := by
  have hne := (closedDyadicTree_shrinksGeometrically.region_nonempty h i).to_subtype
  have hi : (i : ℝ) + 1 ≤ 2 ^ h := by exact_mod_cast i.2
  let p : Icc (0 : ℝ) 1 :=
    ⟨(i + 1) / 2 ^ h, by positivity, by rw [div_le_one (by positivity)]; exact hi⟩
  have hp : p ∈ closedDyadicTree.region h i := by
    rw [mem_closedDyadicTree_region]
    simp only [p]
    constructor <;> field_simp <;> linarith
  refine le_antisymm (ciSup_le fun x ↦ ?_) ?_
  · have hx := (mem_closedDyadicTree_region.1 x.2).2
    rw [meanPayoff_identityLaws, le_div_iff₀ (by positivity), mul_comm]
    exact hx
  · have hbdd : BddAbove (range fun x : closedDyadicTree.region h i ↦ meanPayoff identityLaws x) :=
      ⟨1, by rintro _ ⟨x, rfl⟩; exact meanPayoff_le_one identityLaws (x : Icc (0 : ℝ) 1)⟩
    simpa [meanPayoff_identityLaws, p] using le_ciSup hbdd ⟨p, hp⟩

/-- `c = 0`: the region `[3/4, 1]` has suboptimality `0`, so `f ≥ 1/2` on it. -/
example (y : Icc (0 : ℝ) 1) (hy : y ∈ closedDyadicTree.region 2 3) :
    1 / 2 ≤ meanPayoff identityLaws y := by
  have := closedDyadicTree_shrinksGeometrically.sub_le_meanPayoff_of_suboptimality_le
    identityLaws_isWeaklyLipschitz (i := 3) (c := 0)
    (by rw [iSup_region_meanPayoff_identityLaws, bestMeanPayoff_identityLaws]; norm_num) hy
  rw [bestMeanPayoff_identityLaws, Real.rpow_natCast] at this
  norm_num at this
  linarith

/-- `c = 1/2`: the region `[3/4, 7/8]` has suboptimality `1/8`, so `f ≥ 5/8` on it. -/
example (y : Icc (0 : ℝ) 1) (hy : y ∈ closedDyadicTree.region 3 6) :
    5 / 8 ≤ meanPayoff identityLaws y := by
  have := closedDyadicTree_shrinksGeometrically.sub_le_meanPayoff_of_suboptimality_le
    identityLaws_isWeaklyLipschitz (i := 6) (c := 1 / 2)
    (by
      rw [iSup_region_meanPayoff_identityLaws, bestMeanPayoff_identityLaws, Real.rpow_natCast]
      norm_num) hy
  rw [bestMeanPayoff_identityLaws, Real.rpow_natCast] at this
  norm_num at this
  linarith

/-- `c = 2`, where `max{2c, c + 1} = 2c`: the region `[3/4, 13/16]` has suboptimality `3/16`, so
`f ≥ 1/2` on it. -/
example (y : Icc (0 : ℝ) 1) (hy : y ∈ closedDyadicTree.region 4 12) :
    1 / 2 ≤ meanPayoff identityLaws y := by
  have := closedDyadicTree_shrinksGeometrically.sub_le_meanPayoff_of_suboptimality_le
    identityLaws_isWeaklyLipschitz (i := 12) (c := 2)
    (by
      rw [iSup_region_meanPayoff_identityLaws, bestMeanPayoff_identityLaws, Real.rpow_natCast]
      norm_num) hy
  rw [bestMeanPayoff_identityLaws, Real.rpow_natCast] at this
  norm_num at this
  linarith

end CSLibExtTest.MachineLearning.OptimisticOptimization
