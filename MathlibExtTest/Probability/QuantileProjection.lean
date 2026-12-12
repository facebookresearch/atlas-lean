/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.QuantileProjection

/-!
# Tests for the quantile projection

* **Dirac masses (boundary).** The quantile projection fixes `δ_c` for every `N ≥ 1`.
* **A two-atom law.** For `ν = ½ δ₀ + ½ δ₁`, the quantile distribution with atoms `0` and `1`:
  * with `N = 2` the midpoints `1/4` and `3/4` give the atoms `0` and `1`, so the projection is
    `ν` itself;
  * with `N = 1` (boundary) the single midpoint `1/2` gives the lower atom `0`, since
    `F_ν(0) = 1/2`: the projection is `δ₀`, not `ν` (negative control).
* **Repeated atoms.** The quantile distribution with atoms `0, 0, 1` puts mass `2/3` at `0`.
* **Why midpoints (negative control).** At the level `1 = τ_N`, outside `(0, 1)`, the quantile
  function is set to `0`: for `δ₅` it gives `0`, not `5`, while every midpoint gives `5`.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExtTest.Probability.QuantileProjection

open MathlibExt.Probability.QuantileProjection MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-- The Dirac mass at `c` as a probability measure. -/
noncomputable def dirac (c : ℝ) : ProbabilityMeasure ℝ := ⟨Measure.dirac c, inferInstance⟩

example (N : ℕ) [NeZero N] (c : ℝ) : quantileProj N (dirac c) = dirac c :=
  quantileProj_dirac rfl

/-- The law `½ δ₀ + ½ δ₁`, as the quantile distribution with atoms `0` and `1`. -/
noncomputable def ν : ProbabilityMeasure ℝ := quantileDistribution ![(0 : ℝ), 1]

theorem cdf_ν (x : ℝ) :
    cdf (ν : Measure ℝ) x = if 1 ≤ x then 1 else if 0 ≤ x then 1 / 2 else 0 := by
  rw [cdf_eq_real]
  by_cases h1 : 1 ≤ x
  · have h0 : 0 ≤ x := zero_le_one.trans h1
    simp [ν, measureReal_def, Fin.sum_univ_two, Measure.dirac_apply' _ measurableSet_Iic, h1, h0,
      ENNReal.inv_two_add_inv_two]
  · by_cases h0 : 0 ≤ x
    · simp [ν, measureReal_def, Fin.sum_univ_two, Measure.dirac_apply' _ measurableSet_Iic, h1, h0]
    · simp [ν, measureReal_def, Fin.sum_univ_two, Measure.dirac_apply' _ measurableSet_Iic, h1, h0]

-- A level `u ∈ (0, 1/2]` has quantile `0`, and a level `u ∈ (1/2, 1)` has quantile `1`.
theorem cdfQuantile_ν_of_le {u : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 2) :
    cdfQuantile (ν : Measure ℝ) u = 0 := by
  have hu' : u ∈ Ioo (0 : ℝ) 1 := ⟨hu0, by linarith⟩
  have key : ∀ x : ℝ, cdfQuantile (ν : Measure ℝ) u ≤ x ↔ 0 ≤ x := by
    intro x
    rw [cdfQuantile_le_iff _ hu', cdf_ν]
    split_ifs with h1 h0 <;> constructor <;> intro h <;> linarith
  exact le_antisymm ((key 0).2 le_rfl) ((key _).1 le_rfl)

theorem cdfQuantile_ν_of_lt {u : ℝ} (hu : 1 / 2 < u) (hu1 : u < 1) :
    cdfQuantile (ν : Measure ℝ) u = 1 := by
  have hu' : u ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, hu1⟩
  have key : ∀ x : ℝ, cdfQuantile (ν : Measure ℝ) u ≤ x ↔ 1 ≤ x := by
    intro x
    rw [cdfQuantile_le_iff _ hu', cdf_ν]
    split_ifs with h1 h0 <;> constructor <;> intro h <;> linarith
  exact le_antisymm ((key 1).2 le_rfl) ((key _).1 le_rfl)

-- With `N = 2` the projection of `ν` is `ν`.
example : quantileProj 2 ν = ν := by
  rw [quantileProj_eq]
  conv_rhs => rw [ν]
  congr 1
  funext i
  fin_cases i
  · norm_num
    exact cdfQuantile_ν_of_le (by norm_num) (by norm_num)
  · norm_num
    exact cdfQuantile_ν_of_lt (by norm_num) (by norm_num)

-- With `N = 1` the projection of `ν` is `δ₀`, the Dirac mass at the lower atom.
theorem quantileProj_one_ν : quantileProj 1 ν = dirac 0 := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [quantileProj_eq, coe_quantileDistribution]
  simp only [Nat.cast_one, inv_one, one_smul, Finset.univ_unique, Fin.default_eq_zero,
    Fin.coe_ofNat_eq_mod, Finset.sum_singleton]
  norm_num
  rw [cdfQuantile_ν_of_le (by norm_num) le_rfl]
  rfl

-- The projection is not the identity: `ν` has mass `1/2` at `1`, its projection with `N = 1` none.
example : quantileProj 1 ν ≠ ν := by
  rw [quantileProj_one_ν]
  intro h
  have h1 := congrArg (fun m : ProbabilityMeasure ℝ ↦ (m : Measure ℝ) {1}) h
  simp [dirac, ν, Fin.sum_univ_two] at h1
  exact absurd h1.symm (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top)

-- Repeated atoms: the atoms `0, 0, 1` give `0` mass `2/3`.
example : (quantileDistribution ![(0 : ℝ), 0, 1] : Measure ℝ) {0} = 2 / 3 := by
  simp [Fin.sum_univ_three, ENNReal.div_eq_inv_mul]
  rw [mul_two]

-- Outside `(0, 1)` the quantile function is `0`: at the level `1`, `δ₅` gives `0`, not `5`.
example : cdfQuantile (Measure.dirac (5 : ℝ)) 1 = 0 := by
  simp [cdfQuantile]

end MathlibExtTest.Probability.QuantileProjection
