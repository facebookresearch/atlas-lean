/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.NormalTheoryTwoSample
import Mathlib.Probability.Independence.Integration

/-!
# Pooled statistics for paired differences and trimmed scores

The covariance term gives the exact standard error of a pooled test on differences. The signed
scores of a panel can then be trimmed by magnitude before taking a mean or a midpoint median.
For independent real variables, Jensen's inequality bounds the expected ratio to a positive
square root in terms of the two expectations.
-/

@[expose] public section

namespace ProbabilityTheory.PairedScores

open MeasureTheory MathlibExt.Probability.FiniteProbability

variable {m n : ℕ}

/-- For real vectors `x, r` of length `m` and `y, s` of length `n`, the pooled empirical
covariance is `(Σⱼ (xⱼ−x̄)(rⱼ−r̄) + Σⱼ (yⱼ−ȳ)(sⱼ−s̄))/(m+n−2)`. This total formula is zero
when `m+n=2`; the ordinary pooled estimator requires nonempty groups and `m+n>2`. -/
noncomputable def pooledCov (x r : Fin m → ℝ) (y s : Fin n → ℝ) : ℝ :=
  (sxy x r + sxy y s) / ((m : ℝ) + n - 2)

private lemma mean_sub (x r : Fin n → ℝ) : sampleMean (x - r) = sampleMean x - sampleMean r := by
  simp [sampleMean_eq_sum_div, Pi.sub_apply, Finset.sum_sub_distrib, sub_div]

private lemma ss_sub (x r : Fin n → ℝ) :
    (∑ j, ((x - r) j - sampleMean (x - r)) ^ 2) =
      (∑ j, (x j - sampleMean x) ^ 2) + (∑ j, (r j - sampleMean r) ^ 2) - 2 * sxy x r := by
  rw [mean_sub, sxy, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by simp only [Pi.sub_apply]; ring

/-- For arbitrary real vectors `x, r` of length `m` and `y, s` of length `n`, the pooled
variance `V` satisfies `V(x−r,y−s) = V(x,y) + V(r,s) − 2 pooledCov(x,r,y,s)`.
The identity includes zero degrees of freedom, with division by zero interpreted as zero. -/
theorem pooledVariance_sub (x r : Fin m → ℝ) (y s : Fin n → ℝ) :
    pooledVariance (x - r) (y - s) = pooledVariance x y + pooledVariance r s -
      2 * pooledCov x r y s := by
  simp only [pooledVariance_eq_sampleMean, ss_sub, pooledCov]
  ring

/-- For any real vectors `x, r` of length `m` and `y, s` of length `n`, the zero-contrast
pooled statistic on `x−r,y−s` is `((x̄−ȳ)−(r̄−s̄))/√((V(x,y)+V(r,s)−2C)(1/m+1/n))`,
where `V` is the pooled variance and `C=pooledCov(x,r,y,s)`. Zero standard error gives zero. -/
theorem twoSampleTStatistic_sub (x r : Fin m → ℝ) (y s : Fin n → ℝ) :
    twoSampleTStatistic 0 (x - r) (y - s) =
      ((sampleMean x - sampleMean y) - (sampleMean r - sampleMean s)) /
        Real.sqrt ((pooledVariance x y + pooledVariance r s - 2 * pooledCov x r y s) *
          (1 / (m : ℝ) + 1 / (n : ℝ))) := by
  unfold twoSampleTStatistic
  rw [sub_zero, pooledVariance_sub]
  congr 1
  simp only [sampleMean_eq_sum_div, Fintype.card_fin, Pi.sub_apply, Finset.sum_sub_distrib, sub_div]
  ring

/-- For any finite list of real scores of length `n` and natural trim count `d`, retain
the first `max(n−d,0)` scores in stable order of increasing absolute value, then sort those
retained scores in increasing signed order. Ties at the cutoff favor the earlier entry. -/
noncomputable def retainedScores (drop : ℕ) (scores : List ℝ) : List ℝ :=
  ((scores.insertionSort (fun x y => |x| ≤ |y|)).take (scores.length - drop)).insertionSort (· ≤ ·)

/-- The midpoint median of `retainedScores drop scores`, or `none` if no scores remain.
For an even number of retained scores it averages the two central signed values; for an
odd number it returns the central value. -/
noncomputable def trimmedMedian (drop : ℕ) (scores : List ℝ) : Option ℝ := do
  let xs := retainedScores drop scores
  let lo ← xs[(xs.length - 1) / 2]?
  let hi ← xs[xs.length / 2]?
  return (lo + hi) / 2

/-- The arithmetic mean of `retainedScores drop scores`, or `none` if no scores remain.
The summands are the signed scores, not their magnitudes. -/
noncomputable def trimmedMean (drop : ℕ) (scores : List ℝ) : Option ℝ :=
  let xs := retainedScores drop scores
  if xs.isEmpty then none else some (xs.sum / xs.length)

private lemma inv_sqrt_tangent {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    (3 * a - x) / (2 * a * Real.sqrt a) ≤ 1 / Real.sqrt x := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hp := mul_nonneg (sq_nonneg (Real.sqrt x - Real.sqrt a))
    (show 0 ≤ Real.sqrt x + 2 * Real.sqrt a by positivity)
  nlinarith only [hp, congrArg (· * Real.sqrt x) (Real.sq_sqrt hx.le),
    congrArg (· * Real.sqrt x) (Real.sq_sqrt ha.le),
    congrArg (· * Real.sqrt a) (Real.sq_sqrt ha.le)]

/-- Under a probability law, let `Z,Q` be independent integrable real variables with `Q>0`
almost surely, `1/√Q` integrable, and `E[Z] ≥ 0`. Then `E[Z]/√(E[Q]) ≤ E[Z/√Q]`. -/
theorem mean_div_sqrt_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (Z Q : Ω → ℝ) (hZ : Integrable Z P) (hQ : Integrable Q P)
    (hpositive : ∀ᵐ ω ∂P, 0 < Q ω) (hrec : Integrable (fun ω => 1 / Real.sqrt (Q ω)) P)
    (hind : IndepFun Z Q P) (hz : 0 ≤ ∫ ω, Z ω ∂P) :
    (∫ ω, Z ω ∂P) / Real.sqrt (∫ ω, Q ω ∂P) ≤ ∫ ω, Z ω / Real.sqrt (Q ω) ∂P := by
  let a := ∫ ω, Q ω ∂P
  have hnonneg := hpositive.mono fun ω hω => hω.le
  have ha : 0 < a := by
    refine (integral_nonneg_of_ae hnonneg).lt_of_ne' fun he => ?_
    have hzero := (integral_eq_zero_iff_of_nonneg_ae hnonneg hQ).mp he
    obtain ⟨ω, hp, heq⟩ := (hpositive.and hzero).exists
    exact hp.ne' heq
  have hj : 1 / Real.sqrt a ≤ ∫ ω, 1 / Real.sqrt (Q ω) ∂P := by
    have ht := integral_mono_ae (((integrable_const (3 * a)).sub hQ).div_const
      (2 * a * Real.sqrt a)) hrec (hpositive.mono fun ω hω => inv_sqrt_tangent ha hω)
    simp only [Pi.sub_apply] at ht
    rw [integral_div, integral_sub (integrable_const (3 * a)) hQ] at ht
    simp only [integral_const, probReal_univ, one_smul] at ht
    change (3 * a - a) / (2 * a * Real.sqrt a) ≤ _ at ht
    have he : (3 * a - a) / (2 * a * Real.sqrt a) = 1 / Real.sqrt a := by
      field_simp
      ring
    rwa [he] at ht
  have hi := hind.comp (measurable_id : Measurable (id : ℝ → ℝ))
    (show Measurable (fun x : ℝ => 1 / Real.sqrt x) by fun_prop)
  have hprod := hi.integral_fun_mul_eq_mul_integral hZ.aestronglyMeasurable
    hrec.aestronglyMeasurable
  change (∫ ω, Z ω * (1 / Real.sqrt (Q ω)) ∂P) = _ at hprod
  simp only [mul_one_div, Function.comp_apply, id_eq] at hprod
  rw [hprod]
  simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hj hz

end ProbabilityTheory.PairedScores
