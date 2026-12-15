/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.SizeDependentSplittingVariance
public import MathlibExtTest.Probability.BranchingProcess.SizeDependentSplitting

/-!
# Tests for the mean and variance of the linear replication limit

The tests run on the coordinate array of the product of uniform laws on `[0, 1]`.

* With `v = 1/2` the normalized process `Z n / (3/2) ^ n` from three individuals converges almost
  surely to the limit, which is square integrable with mean `3` and variance
  `3 (1 - 1/2) / (1 + 1/2) = 1`.
* With `v = 1` every individual splits and the limit from three individuals is `3` almost surely
  (`linearLimit_ae_eq_of_one`): the mean `3` agrees with that constant, and the variance is `0`.
* From no individual the limit has mean `0` and variance `0`.
-/

@[expose] public section

namespace MathlibExtTest.Probability.BranchingProcess.SizeDependentSplittingVariance

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathlibExt.Probability.SizeDependentSplitting
open MathlibExtTest.Probability.BranchingProcess.SizeDependentSplitting
open WantedExt.Probability.BranchingProcess.SizeDependentSplittingWanted

/-- The coordinate array `U n j ω = ω (n, j)`. -/
abbrev coordArray : ℕ → ℕ → (ℕ × ℕ → ℝ) → ℝ := fun n j ω => ω (n, j)

/-- The product of uniform laws on `[0, 1]` indexed by `ℕ × ℕ`. -/
noncomputable abbrev unifProd : Measure (ℕ × ℕ → ℝ) := Measure.infinitePi fun _ : ℕ × ℕ => unif

/-- `isUniformArray_coordinates`, stated with `coordArray` and `unifProd`. -/
theorem isUniformArray_coordArray : IsUniformArray coordArray unifProd :=
  isUniformArray_coordinates

/-- With `v = 1/2`, `Z n / (3/2) ^ n` converges almost surely to the limit. -/
theorem ae_tendsto_half :
    ∀ᵐ ω ∂unifProd, Tendsto
      (fun n => (process (fun _ => 1 / 2) coordArray 3 n ω : ℝ) / (3 / 2) ^ n) atTop
      (𝓝 (linearLimit (1 / 2) coordArray 3 ω)) := by
  have h := (tendsto_linearLimit isUniformArray_coordArray (v := 1 / 2) (by norm_num)
    (by norm_num) 3).1
  simpa only [show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num] using h

/-- With `v = 1/2` the limit from three individuals is square integrable. -/
theorem memLp_linearLimit_half : MemLp (linearLimit (1 / 2) coordArray 3) 2 unifProd :=
  (tendsto_linearLimit isUniformArray_coordArray (v := 1 / 2) (by norm_num) (by norm_num)
    3).2.1

/-- With `v = 1/2` the limit from three individuals has mean `3`. -/
theorem integral_linearLimit_half : ∫ ω, linearLimit (1 / 2) coordArray 3 ω ∂unifProd = 3 := by
  rw [(tendsto_linearLimit isUniformArray_coordArray (v := 1 / 2) (by norm_num) (by norm_num)
    3).2.2.1]
  norm_num

/-- With `v = 1/2` the limit from three individuals has variance
`3 (1 - 1/2) / (1 + 1/2) = 1`. -/
theorem variance_linearLimit_half : Var[linearLimit (1 / 2) coordArray 3; unifProd] = 1 := by
  rw [(tendsto_linearLimit isUniformArray_coordArray (v := 1 / 2) (by norm_num) (by norm_num)
    3).2.2.2]
  norm_num

/-- With `v = 1` the mean `3` of the limit from three individuals is the constant to which
`linearLimit_ae_eq_of_one` says the limit is almost surely equal. -/
theorem integral_linearLimit_one :
    ∫ ω, linearLimit 1 coordArray 3 ω ∂unifProd = 3 ∧
      ∫ ω, linearLimit 1 coordArray 3 ω ∂unifProd = ∫ _ω, (3 : ℝ) ∂unifProd := by
  refine ⟨?_, integral_congr_ae (linearLimit_ae_eq_of_one isUniformArray_coordArray 3)⟩
  rw [(tendsto_linearLimit isUniformArray_coordArray one_pos le_rfl 3).2.2.1]
  norm_num

/-- With `v = 1` every individual splits, and the limit has variance `0`. -/
theorem variance_linearLimit_one : Var[linearLimit 1 coordArray 3; unifProd] = 0 := by
  rw [(tendsto_linearLimit isUniformArray_coordArray one_pos le_rfl 3).2.2.2]
  norm_num

/-- From no individual the limit has mean `0` and variance `0`. -/
theorem integral_variance_linearLimit_zero :
    ∫ ω, linearLimit (1 / 2) coordArray 0 ω ∂unifProd = 0 ∧
      Var[linearLimit (1 / 2) coordArray 0; unifProd] = 0 := by
  obtain ⟨-, -, hmean, hvar⟩ := tendsto_linearLimit isUniformArray_coordArray (v := 1 / 2)
    (by norm_num) (by norm_num) 0
  rw [hmean, hvar]
  norm_num

end MathlibExtTest.Probability.BranchingProcess.SizeDependentSplittingVariance
