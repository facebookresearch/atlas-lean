/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.DriftDivisionThreshold
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Tests for the extinction threshold of tumour cell lineages: the exponential closed form
`m_* = λ` and `ℒ(m) = λ / (λ + m)`, the signs of `2 ℒ(m) - 1` in the subcritical, critical and
supercritical regimes (with the threshold located from these signs alone), strict monotonicity
on explicit values, the deterministic threshold `log 2 / τ`, a Gamma closed form, and the lineage
Galton–Watson process at the critical rate (offspring `0` or `2` with probability `1/2` each,
extinction certain) and at a supercritical rate (extinction probability `1/2`). -/

public section

namespace DomainsTest.Biology.CancerGenomics.DriftDivisionThreshold

open MeasureTheory ProbabilityTheory Set
open Domains.Biology.CancerGenomics.DriftDivisionThreshold
open MathlibExt.Probability.GaltonWatson

/-- Exponential cycle lengths are almost surely positive. -/
lemma expMeasure_Iic (r : ℝ) : expMeasure r (Iic 0) = 0 :=
  gammaMeasure_Iic_zero 1 r

/-! ### Exponential cycle lengths -/

/-- The Laplace transform of the exponential law of rate `2` at `m = 1` is `2 / 3`. -/
example : cycleLaplace (expMeasure 2) 1 = 2 / 3 := by
  rw [(extinctionThreshold_expMeasure (by norm_num : (0 : ℝ) < 2)).1 1 (by norm_num)]
  norm_num

/-- Exponential cycle lengths of rate `λ` have extinction threshold `m_* = λ`. -/
example : extinctionThreshold (expMeasure 3) = 3 :=
  (extinctionThreshold_expMeasure (by norm_num)).2

/-- Without therapy each cell leaves two daughters on average. -/
example : meanOffspring (expMeasure 1) 0 = 2 := by
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  exact meanOffspring_zero

/-- Subcritical: for rate `1` and `m = 2`, `2 ℒ(2) = 2 / 3 < 1`, which places the threshold
below `2`. -/
example : meanOffspring (expMeasure 1) 2 = 2 / 3 ∧ extinctionThreshold (expMeasure 1) < 2 := by
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  have h : meanOffspring (expMeasure 1) 2 = 2 / 3 := by
    rw [meanOffspring, (extinctionThreshold_expMeasure one_pos).1 2 (by norm_num)]
    norm_num
  refine ⟨h, (extinctionThreshold_lt_iff (expMeasure_Iic 1) (by norm_num)).2 ?_⟩
  rw [h]
  norm_num

/-- Supercritical: for rate `1` and `m = 1/2`, `2 ℒ(1/2) = 4 / 3 > 1`, which places the
threshold above `1/2`. -/
example :
    meanOffspring (expMeasure 1) (1 / 2) = 4 / 3 ∧ 1 / 2 < extinctionThreshold (expMeasure 1) := by
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  have h : meanOffspring (expMeasure 1) (1 / 2) = 4 / 3 := by
    rw [meanOffspring, (extinctionThreshold_expMeasure one_pos).1 (1 / 2) (by norm_num)]
    norm_num
  refine ⟨h, (lt_extinctionThreshold_iff (expMeasure_Iic 1) (by norm_num)).2 ?_⟩
  rw [h]
  norm_num

/-- Critical: at `m = m_* = 1` the mean offspring number is exactly `1`, and the threshold is
characterized by this equation. -/
example : meanOffspring (expMeasure 1) 1 = 1 ∧ extinctionThreshold (expMeasure 1) = 1 := by
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  have h : meanOffspring (expMeasure 1) 1 = 1 := by
    rw [meanOffspring, (extinctionThreshold_expMeasure one_pos).1 1 (by norm_num)]
    norm_num
  exact ⟨h, (extinctionThreshold_eq_iff (expMeasure_Iic 1) zero_le_one).2 h⟩

/-- Strict monotonicity on explicit values: `2 ℒ(2) = 2/3 < 4/3 = 2 ℒ(1/2)`. -/
example : meanOffspring (expMeasure 1) 2 < meanOffspring (expMeasure 1) (1 / 2) := by
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  exact strictAntiOn_meanOffspring (expMeasure_Iic 1) (by norm_num : (1 / 2 : ℝ) ∈ Ici 0)
    (by norm_num : (2 : ℝ) ∈ Ici 0) (by norm_num)

/-! ### Deterministic and Gamma cycle lengths -/

/-- A deterministic cycle length `τ = 1` has threshold `log 2`. -/
example : extinctionThreshold (Measure.dirac (1 : ℝ)) = Real.log 2 := by
  rw [(extinctionThreshold_dirac one_pos).2, div_one]

/-- For a deterministic cycle length `τ = 1` and `m = 1`, the mean offspring number is
`2 e⁻¹ < 1`, so `m = 1` is subcritical and the threshold `log 2` is below `1`. -/
example : meanOffspring (Measure.dirac (1 : ℝ)) 1 < 1 ∧ Real.log 2 < 1 := by
  have hdir : Measure.dirac (1 : ℝ) (Iic 0) = 0 := by
    simp [Measure.dirac_apply' _ measurableSet_Iic]
  have h : meanOffspring (Measure.dirac (1 : ℝ)) 1 < 1 := by
    rw [meanOffspring, (extinctionThreshold_dirac one_pos).1, mul_one, Real.exp_neg]
    have := Real.exp_one_gt_d9
    rw [mul_inv_lt_iff₀ (Real.exp_pos 1)]
    linarith
  refine ⟨h, ?_⟩
  rw [← div_one (Real.log 2), ← (extinctionThreshold_dirac one_pos).2]
  exact (extinctionThreshold_lt_iff hdir zero_le_one).2 h

/-- Gamma cycle lengths with shape `2` and scale `2`: `ℒ(1) = (1 + 2)^(-2) = 1/9` and
`m_* = (√2 - 1) / 2`. -/
example : cycleLaplace (gammaMeasure 2 2⁻¹) 1 = 1 / 9 ∧
    extinctionThreshold (gammaMeasure 2 2⁻¹) = (2 ^ (1 / 2 : ℝ) - 1) / 2 := by
  refine ⟨?_, extinctionThreshold_gammaMeasure (by norm_num) (by norm_num)⟩
  rw [cycleLaplace_gammaMeasure (by norm_num) (by norm_num) (by norm_num), Real.rpow_neg
    (by norm_num), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  norm_num

/-! ### The lineage Galton–Watson process -/

/-- At the critical rate (exponential rate `1`, `m = 1`) the lineage offspring number is `0` or
`2` with probability `1/2` each, and extinction is certain. -/
example : lineageOffspring (expMeasure 1) 1 =
      ENNReal.ofReal (1 / 2) • Measure.dirac 0 + ENNReal.ofReal (1 / 2) • Measure.dirac 2 ∧
    extinctionProb (lineageOffspring (expMeasure 1) 1) = 1 := by
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  have hL : cycleLaplace (expMeasure 1) 1 = 1 / 2 := by
    rw [(extinctionThreshold_expMeasure one_pos).1 1 zero_le_one]
    norm_num
  refine ⟨by rw [lineageOffspring, hL, binaryOffspring]; norm_num, ?_⟩
  rw [extinctionProb_lineageOffspring_eq_one_iff (expMeasure_Iic 1) zero_le_one,
    (extinctionThreshold_expMeasure one_pos).2]

/-- At a supercritical rate (exponential rate `1`, `m = 1/2`) extinction is not certain: the
threshold criterion rules it out, and the binary-law closed form `(1 - p) / p` at the survival
probability `p = ℒ(1/2) = 2/3` gives extinction probability `1/2`. -/
example : extinctionProb (lineageOffspring (expMeasure 1) (1 / 2)) ≠ 1 ∧
    extinctionProb (lineageOffspring (expMeasure 1) (1 / 2)) = 1 / 2 := by
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  have hL : cycleLaplace (expMeasure 1) (1 / 2) = 2 / 3 := by
    rw [(extinctionThreshold_expMeasure one_pos).1 (1 / 2) (by norm_num)]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [Ne, extinctionProb_lineageOffspring_eq_one_iff (expMeasure_Iic 1) (by norm_num),
      (extinctionThreshold_expMeasure one_pos).2]
    norm_num
  · rw [lineageOffspring, hL, extinctionProb_binaryOffspring_of_gt (by norm_num) (by norm_num)
      (by norm_num)]
    norm_num

/-- The lineage mean is the mean offspring number: `2 ℒ(1) = 1` at the critical rate. -/
example : mean (lineageOffspring (expMeasure 1) 1) = 1 := by
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  rw [mean_lineageOffspring, meanOffspring, (extinctionThreshold_expMeasure one_pos).1 1
    zero_le_one]
  norm_num

end DomainsTest.Biology.CancerGenomics.DriftDivisionThreshold
