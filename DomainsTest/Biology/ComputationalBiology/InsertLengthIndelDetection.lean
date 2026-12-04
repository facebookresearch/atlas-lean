/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.InsertLengthIndelDetection
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProductMeasure

/-!
# Tests for sampling and covering probabilities for insert-length detection of indels

Direct evaluations of every definition at asymmetric parameters (read length `5`, variant size
`10`, genome length `100`, library mean `30`):

* `minLength` (`20` for an insertion, `10` for a deletion) and `coverDenominator`;
* `spanProb` for insert lengths at least and less than the minimum admissible length, for both
  zygosities;
* `coverProb` for a degenerate library (standard deviation `0`) and for standard deviation `2`
  at `m = μ` (`√(4 / (2π)) / 100`), and `coverRate` (`2` for ten inserts, `0` for a negative
  genome length);
* `meanLength` for two and three spanning inserts and for none;
* `IsNullModel` for i.i.d. `N(0, 4)` coordinates of the infinite product with standard deviation
  `2` (a positive example) and standard deviation `1` (a negative example);
* `samplingProbTwoTailed` and `samplingProbOneTailed` at `s = 2`, `δ = 3`, `k = 8` (argument
  `3`) and at `k = 0`;
* `confidenceProbTwoTailed` and `confidenceProbOneTailed` at rate `0` and, for `δ = 0`, at rate
  `1`;
* `falsePositiveStandard` and `falsePositiveSymmetric` with no inserts, and the rates of the
  standard model for an insertion (`1 / 10`) and a deletion (`1 / 5`) at standard deviation `0`;
* at rate `1`, `s = 2` and `δ = 3`: both confidence probabilities as explicit Poisson series, the
  two-tailed one positive and the one-tailed one exceeding `1 / 2`; at `s = 0` the one-tailed
  confidence probability is `1 / 2` at every rate;
* `falsePositiveStandard` (insertion `m = 20`, deletion `m = 10`) and `falsePositiveSymmetric`
  (`m = 10`) at `s = 2`, and `IsNullModel` at the nonzero mean `1` with mean `0` rejected.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal
open Domains.Biology.ComputationalBiology.InsertLengthIndelDetection

namespace DomainsTest.Biology.ComputationalBiology.InsertLengthIndelDetection

example : minLength 5 10 .insertion = 20 := by norm_num [minLength]

example : minLength 5 10 .deletion = 10 := by norm_num [minLength]

example : coverDenominator 100 .homozygous = 100 := rfl

example : coverDenominator 100 .heterozygous = 200 := by norm_num [coverDenominator]

example : spanProb 100 10 .homozygous 30 = 1 / 5 := by norm_num [spanProb, coverDenominator]

example : spanProb 100 10 .heterozygous 30 = 1 / 10 := by
  norm_num [spanProb, coverDenominator]

example : spanProb 100 10 .homozygous 5 = 0 := by norm_num [spanProb, coverDenominator]

/-- For a degenerate library (standard deviation `0`) the covering probability is the covering
probability of an insert of the mean length. -/
theorem coverProb_zero (G m μ : ℝ) (z : Zygosity) :
    coverProb G m μ 0 z = spanProb G m z μ := by
  unfold coverProb
  rw [show ((0 : ℝ) ^ 2).toNNReal = 0 by norm_num, gaussianReal_zero_var, integral_dirac]

example : coverProb 100 10 30 0 .homozygous = 1 / 5 := by
  rw [coverProb_zero]
  norm_num [spanProb, coverDenominator]

/-- Standard deviation `2` with `m = μ`: `E[max (L - 30) 0] / 100 = √(4 / (2π)) / 100`. -/
example : coverProb 100 30 30 2 .homozygous = √(4 / (2 * π)) / 100 := by
  have hv : ((2 : ℝ) ^ 2).toNNReal ≠ 0 := by norm_num
  have hc : ((((2 : ℝ) ^ 2).toNNReal : ℝ≥0) : ℝ) = 4 := by norm_num
  unfold coverProb spanProb coverDenominator
  rw [integral_div, integral_max_sub_gaussianReal 30 30 hv, hc]
  simp

example : coverRate 10 100 10 30 0 .homozygous = 2 := by
  unfold coverRate
  rw [coverProb_zero]
  norm_num [spanProb, coverDenominator]

example : coverRate 10 (-100) 10 30 0 .homozygous = 0 := by
  unfold coverRate
  rw [coverProb_zero]
  norm_num [spanProb, coverDenominator]

example : meanLength (fun _ : Unit => 2) (fun i _ => (i : ℝ)) () = 1 / 2 := by
  norm_num [meanLength, Finset.sum_range_succ]

example : meanLength (fun _ : Unit => 3) (fun i _ => (i : ℝ) ^ 2) () = 5 / 3 := by
  norm_num [meanLength, Finset.sum_range_succ]

example : meanLength (fun _ : Unit => 0) (fun i _ => (i : ℝ) + 7) () = 0 := by
  simp [meanLength]

/-- Positive example: the coordinates of the infinite product of `N(0, 4)` laws, with no
spanning insert, form a null model with mean `0` and standard deviation `2`. -/
theorem isNullModel_infinitePi :
    IsNullModel (Measure.infinitePi fun _ : ℕ => gaussianReal 0 4) (fun _ => 0)
      (fun i ω => ω i) 0 2 := by
  have h4 : ((2 : ℝ) ^ 2).toNNReal = 4 := by
    rw [show (2 : ℝ) ^ 2 = ((4 : ℝ≥0) : ℝ) by norm_num, Real.toNNReal_coe]
  refine ⟨measurable_const, fun i => measurable_pi_apply i, fun i => ?_, ?_, ?_⟩
  · rw [h4]
    exact ⟨(measurable_pi_apply i).aemeasurable,
      (measurePreserving_eval_infinitePi (fun _ : ℕ => gaussianReal 0 4) i).map_eq⟩
  · exact iIndepFun_infinitePi (P := fun _ : ℕ => gaussianReal 0 4) (X := fun _ x => x)
      fun _ => measurable_id
  · exact indepFun_const_left _ _

/-- Negative example: with standard deviation `1` the same coordinates form no null model. -/
theorem not_isNullModel_infinitePi :
    ¬ IsNullModel (Measure.infinitePi fun _ : ℕ => gaussianReal 0 4) (fun _ => 0)
      (fun i ω => ω i) 0 1 := by
  intro h
  have hlaw := (h.hasLaw_L 0).map_eq
  rw [(measurePreserving_eval_infinitePi (fun _ : ℕ => gaussianReal 0 4) 0).map_eq] at hlaw
  have hv := (gaussianReal_ext_iff.mp hlaw).2
  rw [show ((1 : ℝ) ^ 2).toNNReal = 1 by norm_num] at hv
  norm_num at hv

example : samplingProbTwoTailed 2 3 8 = erf 3 := by
  unfold samplingProbTwoTailed
  congr 1
  rw [Nat.cast_ofNat, show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, sqrt_mul' _ (by norm_num),
    sqrt_sq (by norm_num)]
  have : √(2 : ℝ) ≠ 0 := by positivity
  field_simp

example : samplingProbOneTailed 2 3 8 = (1 + erf 3) / 2 := by
  unfold samplingProbOneTailed
  congr 3
  rw [Nat.cast_ofNat, show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, sqrt_mul' _ (by norm_num),
    sqrt_sq (by norm_num)]
  have : √(2 : ℝ) ≠ 0 := by positivity
  field_simp

example : samplingProbTwoTailed 2 3 0 = 0 := by
  unfold samplingProbTwoTailed
  simp [erf]

example : samplingProbOneTailed 2 3 0 = 1 / 2 := by
  unfold samplingProbOneTailed
  simp [erf]

private theorem poisson_zero_real (k : ℕ) :
    (poissonMeasure 0).real {k} = if k = 0 then 1 else 0 := by
  rw [poissonMeasure_real_singleton]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · simp [hk.ne', zero_pow hk.ne']

/-- With rate `0` the one-tailed confidence probability is the `k = 0` value `1 / 2`. -/
theorem confidenceProbOneTailed_zero_rate : confidenceProbOneTailed 0 2 3 = 1 / 2 := by
  unfold confidenceProbOneTailed samplingProbOneTailed
  rw [tsum_eq_single 0 fun k hk => by simp [poisson_zero_real, hk]]
  simp [poisson_zero_real, erf]

example : confidenceProbTwoTailed 0 2 3 = 0 := by
  unfold confidenceProbTwoTailed samplingProbTwoTailed
  rw [tsum_eq_single 0 fun k hk => by simp [poisson_zero_real, hk]]
  simp [erf]

/-- For `δ = 0` every one-tailed sampling probability is `1 / 2`, so the one-tailed confidence
probability at rate `1` is `1 / 2`; a sum starting at `k = 1` would give `(1 - e⁻¹) / 2`. -/
example : confidenceProbOneTailed 1 2 0 = 1 / 2 := by
  unfold confidenceProbOneTailed samplingProbOneTailed
  simp only [zero_mul, zero_div, erf_zero, add_zero]
  rw [tsum_mul_right]
  have h := (hasSum_one_poissonMeasure 1).tsum_eq
  simp only [poissonMeasure_real_singleton]
  rw [h]
  norm_num

example : falsePositiveSymmetric 0 100 5 30 2 3 .homozygous = 1 := by
  unfold falsePositiveSymmetric coverRate
  simp only [Nat.cast_zero, zero_mul, Real.toNNReal_zero]
  unfold confidenceProbTwoTailed samplingProbTwoTailed
  rw [tsum_eq_single 0 fun k hk => by simp [poisson_zero_real, hk]]
  simp [erf]

example : falsePositiveStandard 0 100 5 30 2 3 .insertion .homozygous = 1 / 2 := by
  unfold falsePositiveStandard coverRate
  simp only [Nat.cast_zero, zero_mul, Real.toNNReal_zero]
  rw [confidenceProbOneTailed_zero_rate]
  norm_num

/-- With standard deviation `0`, the rate the standard model passes for an insertion is
`(30 - 20) / 100`; the one-tailed confidence probability itself is `1 / 2` at every rate for
`s = 0` (`cp1_s0`). -/
example : falsePositiveStandard 1 100 5 30 0 10 .insertion .homozygous
    = 1 - confidenceProbOneTailed (1 / 10) 0 10 := by
  unfold falsePositiveStandard coverRate
  rw [coverProb_zero]
  congr 2
  rw [show (1 / 10 : ℝ≥0) = ((1 / 10 : ℝ)).toNNReal by
    rw [Real.toNNReal_div' (by norm_num)]; simp]
  congr 1
  norm_num [spanProb, coverDenominator, minLength]

/-- With standard deviation `0`, the rate the standard model passes for a deletion is
`(30 - 10) / 100`; the one-tailed confidence probability itself is `1 / 2` at every rate for
`s = 0` (`cp1_s0`). -/
example : falsePositiveStandard 1 100 5 30 0 10 .deletion .homozygous
    = 1 - confidenceProbOneTailed (1 / 5) 0 10 := by
  unfold falsePositiveStandard coverRate
  rw [coverProb_zero]
  congr 2
  rw [show (1 / 5 : ℝ≥0) = ((1 / 5 : ℝ)).toNNReal by
    rw [Real.toNNReal_div' (by norm_num)]; simp]
  congr 1
  norm_num [spanProb, coverDenominator, minLength]

theorem wsum (r : ℝ≥0) : ∑' k : ℕ, (poissonMeasure r).real {k} = 1 := by
  simp only [poissonMeasure_real_singleton]
  exact (hasSum_one_poissonMeasure r).tsum_eq

theorem summable_w (r : ℝ≥0) : Summable fun k : ℕ => (poissonMeasure r).real {k} := by
  simp only [poissonMeasure_real_singleton]
  exact (hasSum_one_poissonMeasure r).summable

-- For `s = 0` the one-tailed confidence probability is `1 / 2` at every rate.
theorem cp1_s0 (r : ℝ≥0) (δ : ℝ) : confidenceProbOneTailed r 0 δ = 1 / 2 := by
  unfold confidenceProbOneTailed samplingProbOneTailed
  simp only [zero_mul, div_zero, erf_zero, add_zero]
  rw [tsum_mul_right, wsum]
  norm_num

theorem erf_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ erf x := by
  rw [erf_eq_two_mul_cdf_sub_one]
  have h := (strictMono_cdf_gaussianReal 0 (v := 1) one_ne_zero).monotone
    (show (0 : ℝ) ≤ √2 * x by positivity)
  rw [cdf_gaussianReal_zero] at h
  linarith

theorem erf_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < erf x := by
  rw [erf_eq_two_mul_cdf_sub_one]
  have h := strictMono_cdf_gaussianReal 0 (v := 1) one_ne_zero
    (show (0 : ℝ) < √2 * x by positivity)
  rw [cdf_gaussianReal_zero] at h
  linarith

theorem erf_le_one_x (x : ℝ) : erf x ≤ 1 := by
  rw [erf_eq_two_mul_cdf_sub_one]
  have := cdf_le_one (gaussianReal 0 1) (√2 * x)
  linarith

-- The two-tailed confidence probability at rate `1`, `s = 2`, `δ = 3` as an explicit series.
theorem s1 : confidenceProbTwoTailed 1 2 3
    = ∑' k : ℕ, rexp (-1) / k.factorial * erf (3 * √k / (2 * √2)) := by
  unfold confidenceProbTwoTailed samplingProbTwoTailed
  congr 1
  ext k
  rw [poissonMeasure_real_singleton]
  push_cast
  ring

-- The one-tailed confidence probability at rate `1`, `s = 2`, `δ = 3` as an explicit series.
theorem s3 : confidenceProbOneTailed 1 2 3
    = ∑' k : ℕ, rexp (-1) / k.factorial * ((1 + erf (3 * √k / (2 * √2))) / 2) := by
  unfold confidenceProbOneTailed samplingProbOneTailed
  congr 1
  ext k
  rw [poissonMeasure_real_singleton]
  push_cast
  ring

theorem hs2 : Summable fun k : ℕ => (poissonMeasure 1).real {k} * samplingProbTwoTailed 2 3 k :=
  Summable.of_nonneg_of_le
    (fun k => mul_nonneg measureReal_nonneg (erf_nonneg_of_nonneg (by positivity)))
    (fun k => mul_le_of_le_one_right measureReal_nonneg (erf_le_one_x _)) (summable_w 1)

-- The two-tailed confidence probability at rate `1`, `s = 2`, `δ = 3` is positive.
theorem s2 : 0 < confidenceProbTwoTailed 1 2 3 := by
  unfold confidenceProbTwoTailed
  refine Summable.tsum_pos hs2
    (fun k => mul_nonneg measureReal_nonneg (erf_nonneg_of_nonneg (by positivity))) 1 ?_
  refine mul_pos ?_ (erf_pos_of_pos (by positivity))
  rw [poissonMeasure_real_singleton]
  positivity

-- The one-tailed confidence probability at rate `1`, `s = 2`, `δ = 3` exceeds `1 / 2`.
theorem s4 : 1 / 2 < confidenceProbOneTailed 1 2 3 := by
  have e : confidenceProbOneTailed 1 2 3
      = (∑' k : ℕ, (poissonMeasure 1).real {k}) / 2 + confidenceProbTwoTailed 1 2 3 / 2 := by
    unfold confidenceProbOneTailed confidenceProbTwoTailed
    rw [← tsum_div_const, ← tsum_div_const,
      ← Summable.tsum_add ((summable_w 1).div_const 2) (hs2.div_const 2)]
    congr 1
    ext k
    unfold samplingProbOneTailed samplingProbTwoTailed
    ring
  rw [e, wsum]
  linarith [s2]

-- Standard model at `s = 2`: the insertion uses `m = 20` and the deletion `m = 10`.
example : falsePositiveStandard 1 100 5 30 2 10 .insertion .homozygous
    = 1 - confidenceProbOneTailed (coverRate 1 100 20 30 2 .homozygous) 2 10 := by
  unfold falsePositiveStandard
  norm_num [minLength]

example : falsePositiveStandard 1 100 5 30 2 10 .deletion .homozygous
    = 1 - confidenceProbOneTailed (coverRate 1 100 10 30 2 .homozygous) 2 10 := by
  unfold falsePositiveStandard
  norm_num [minLength]

-- Symmetric model at `s = 2`: `m = 2r = 10`.
example : falsePositiveSymmetric 1 100 5 30 2 3 .homozygous
    = 1 - confidenceProbTwoTailed (coverRate 1 100 10 30 2 .homozygous) 2 3 := by
  unfold falsePositiveSymmetric
  norm_num

-- `IsNullModel` at the nonzero mean `1`: a positive and a negative example.
theorem nm_pos : IsNullModel (Measure.infinitePi fun _ : ℕ => gaussianReal 1 4) (fun _ => 0)
    (fun i ω => ω i) 1 2 := by
  have h4 : ((2 : ℝ) ^ 2).toNNReal = 4 := by
    rw [show (2 : ℝ) ^ 2 = ((4 : ℝ≥0) : ℝ) by norm_num, Real.toNNReal_coe]
  refine ⟨measurable_const, fun i => measurable_pi_apply i, fun i => ?_, ?_, ?_⟩
  · rw [h4]
    exact ⟨(measurable_pi_apply i).aemeasurable,
      (measurePreserving_eval_infinitePi (fun _ : ℕ => gaussianReal 1 4) i).map_eq⟩
  · exact iIndepFun_infinitePi (P := fun _ : ℕ => gaussianReal 1 4) (X := fun _ x => x)
      fun _ => measurable_id
  · exact indepFun_const_left _ _

theorem nm_neg : ¬ IsNullModel (Measure.infinitePi fun _ : ℕ => gaussianReal 1 4) (fun _ => 0)
    (fun i ω => ω i) 0 2 := by
  intro h
  have hlaw := (h.hasLaw_L 0).map_eq
  rw [(measurePreserving_eval_infinitePi (fun _ : ℕ => gaussianReal 1 4) 0).map_eq] at hlaw
  have hm := (gaussianReal_ext_iff.mp hlaw).1
  norm_num at hm

end DomainsTest.Biology.ComputationalBiology.InsertLengthIndelDetection
