/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import MathlibExt.Probability.Distributions.PoissonGamma

/-!
# Zero-truncated Poisson counts of at least two

For a Poisson count `N` with mean `r > 0`, the law of `N` given `N ≥ 1` is the zero-truncated
Poisson law. This file computes its point masses, `Pr(N = n | N ≥ 1) = r ^ n / (n! (e^r - 1))`
for `n ≥ 1`, and the probability that such a count is at least two,
`Pr(N ≥ 2 | N ≥ 1) = 1 - r / (e^r - 1)`, and shows that the latter is strictly increasing in `r`
and equals `r / 2 - r ^ 2 / 12 + O(r ^ 3)` as `r` tends to `0` through positive values.

## Main results

* `poissonMeasure_cond_real_Ici_one_singleton`: for `0 < r`, `Po(r)[|Ici 1].real {n}` is
  `r ^ n / (n! (exp r - 1))` for `n ≥ 1`, and `0` for `n = 0`.
* `poissonMeasure_cond_real_Ici_two`: `Po(r)[|Ici 1].real (Ici 2) = 1 - r / (exp r - 1)` for
  `0 < r`.
* `strictMonoOn_poissonMeasure_cond_real_Ici_two`: this probability is strictly increasing in
  `r` on `Ioi 0`.
* `poissonMeasure_cond_real_Ici_two_sub_isBigO`: it equals `r / 2 - r ^ 2 / 12 + O(r ^ 3)` as
  `r → 0` within `Ioi 0`.

## Implementation notes

Poisson means are nonnegative reals `r : ℝ≥0`, as for Mathlib's `Po(r)`, and the conditional law
is Mathlib's `Po(r)[|Ici 1]`. The tails of `Po(r)` come from `poissonMeasure_real_Ici`.

## References

The probability is the multiplet fraction of droplet single-cell sequencing under Poisson loading
of cells into partitions:

* G. X. Y. Zheng et al., "Massively parallel digital transcriptional profiling of single cells",
  Nature Communications 8 (2017), 14049, <https://doi.org/10.1038/ncomms14049>, Results
  ("Technical demonstration with cell lines and synthetic RNAs") and Discussion, model the loading
  as Poisson.
* J. D. Bloom, "Estimating the frequency of multiplets in single-cell RNA sequencing from
  cell-mixing experiments", PeerJ 6 (2018), e5578, <https://doi.org/10.7717/peerj.5578>, Results
  ("Derivation of multiplet frequency from observed numbers of pure and mixed-cell droplets"),
  Eq. (3), derives the multiplet frequency `Pr(N ≥ 2 | N ≥ 1)` under Poisson loading; the exponent
  published as `−μ₁ + μ₂` in its numerator stands for `−(μ₁ + μ₂)`.
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory Set Filter Asymptotics Real
open scoped NNReal ENNReal Topology

private lemma cond_real_apply {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {s : Set Ω}
    (hs : MeasurableSet s) (t : Set Ω) : μ[|s].real t = (μ.real s)⁻¹ * μ.real (s ∩ t) := by
  rw [measureReal_def, cond_apply hs, ENNReal.toReal_mul, ENNReal.toReal_inv, measureReal_def,
    measureReal_def]

/-- **Probability that a zero-truncated Poisson count is at least two.** If `N` is Poisson with
mean `r > 0`, then `Pr(N ≥ 2 | N ≥ 1) = 1 - r / (e^r - 1)`. Here `r` is a nonnegative real, and
`Po(r)[|Ici 1]` is the Poisson law conditioned on `N ≥ 1`, the zero-truncated Poisson law.

In droplet single-cell sequencing this is the multiplet frequency under Poisson loading of cells
into droplets, which J. D. Bloom, PeerJ 6 (2018), e5578, Results, Eq. (3), derives for two cell
types loaded with means `μ₁` and `μ₂`, `r = μ₁ + μ₂` (the exponent published there as
`−μ₁ + μ₂` stands for `−(μ₁ + μ₂)`). -/
theorem poissonMeasure_cond_real_Ici_two {r : ℝ≥0} (hr : 0 < r) :
    Po(r)[|Ici 1].real (Ici 2) = 1 - r / (exp r - 1) := by
  rw [cond_real_apply measurableSet_Ici, Ici_inter_Ici, show (1 : ℕ) ⊔ 2 = 2 from rfl,
    poissonMeasure_real_Ici, poissonMeasure_real_Ici]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, Nat.factorial_zero,
    Nat.factorial_one, Nat.cast_one, div_one, mul_one, zero_add]
  have hr' : (0 : ℝ) < r := hr
  have h1 : 0 < exp (r : ℝ) - 1 := by linarith [add_one_lt_exp hr'.ne']
  have h2 : 0 < exp (r : ℝ) := exp_pos _
  rw [exp_neg]
  field_simp
  ring

/-- **Point masses of the zero-truncated Poisson law.** If `N` is Poisson with mean `r > 0`, then
`Pr(N = n | N ≥ 1) = r ^ n / (n! (e^r - 1))` for every `n ≥ 1`, and `Pr(N = 0 | N ≥ 1) = 0`. Here
`r` is a nonnegative real, and `Po(r)[|Ici 1]` is the Poisson law conditioned on `N ≥ 1`.

Source: derived here, from Mathlib's `Po(r)`; N. W. Barendregt, P. J. Thomas, J. Math. Biol. 86
(2023), 30, Appendix C, Eq. (C5), write the zero-truncated Poisson law in this form. -/
theorem poissonMeasure_cond_real_Ici_one_singleton {r : ℝ≥0} (hr : 0 < r) (n : ℕ) :
    Po(r)[|Ici 1].real {n} =
      if 1 ≤ n then (r : ℝ) ^ n / (n.factorial * (exp r - 1)) else 0 := by
  rw [cond_real_apply measurableSet_Ici, poissonMeasure_real_Ici]
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
  have hr' : (0 : ℝ) < r := hr
  split_ifs with hn
  · rw [Set.inter_eq_right.2 (Set.singleton_subset_iff.2 hn), poissonMeasure_real_singleton,
      exp_neg]
    have h1 : exp (r : ℝ) - 1 ≠ 0 := by linarith [add_one_lt_exp hr'.ne']
    have h2 : exp (r : ℝ) ≠ 0 := (exp_pos _).ne'
    have h3 : 1 - (exp (r : ℝ))⁻¹ ≠ 0 := by
      rw [sub_ne_zero, ne_comm, inv_ne_one]
      exact (one_lt_exp_iff.2 hr').ne'
    field_simp
  · rw [Set.inter_singleton_eq_empty.2 (by simpa using hn)]
    simp

private lemma strictAntiOn_div_exp_sub_one :
    StrictAntiOn (fun r : ℝ => r / (exp r - 1)) (Ioi 0) := by
  intro a (ha : 0 < a) b (hb : 0 < b) hab
  have hs := strictConvexOn_exp.secant_strict_mono (a := 0) (x := a) (y := b) (mem_univ _)
    (mem_univ _) (mem_univ _) ha.ne' hb.ne' hab
  simp only [exp_zero, sub_zero] at hs
  have ha' : 0 < (exp a - 1) / a := div_pos (by linarith [add_one_lt_exp ha.ne']) ha
  change b / (exp b - 1) < a / (exp a - 1)
  rw [← inv_div, ← inv_div (exp a - 1)]
  exact inv_strictAnti₀ ha' hs

/-- **A zero-truncated Poisson count is more often at least two for a larger mean.** For `N`
Poisson with mean `r`, the probability `Pr(N ≥ 2 | N ≥ 1)` is strictly increasing in `r` on
`(0, ∞)`, `r` ranging over the nonnegative reals. -/
theorem strictMonoOn_poissonMeasure_cond_real_Ici_two :
    StrictMonoOn (fun r : ℝ≥0 => Po(r)[|Ici 1].real (Ici 2)) (Ioi 0) := by
  intro a (ha : 0 < a) b (hb : 0 < b) hab
  simp only [poissonMeasure_cond_real_Ici_two ha, poissonMeasure_cond_real_Ici_two hb]
  exact sub_lt_sub_left (strictAntiOn_div_exp_sub_one (show (0 : ℝ) < a from ha)
    (show (0 : ℝ) < b from hb) (show (a : ℝ) < b from hab)) 1

-- The remainder of the second-order expansion of `1 - r / (e^r - 1)` is at most `r ^ 3` on
-- `(0, 1]`.
private lemma abs_one_sub_div_exp_sub_one_sub_le {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    |1 - r / (exp r - 1) - (r / 2 - r ^ 2 / 12)| ≤ r ^ 3 := by
  have hE : r ≤ exp r - 1 := by linarith [add_one_le_exp r]
  have hEpos : 0 < exp r - 1 := lt_of_lt_of_le hr0 hE
  have hb := Real.exp_bound (x := r) (by rw [abs_of_pos hr0]; exact hr1) (n := 4) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, abs_of_pos hr0] at hb
  norm_num at hb
  set R := exp r - (1 + r + r ^ 2 / 2 + r ^ 3 / 6) with hR
  have hRb : |R| ≤ r ^ 4 * (5 / 96) := by
    convert hb using 2
  have key : 1 - r / (exp r - 1) - (r / 2 - r ^ 2 / 12) =
      ((-(r ^ 4) / 24 + r ^ 5 / 72) + R * (1 - r / 2 + r ^ 2 / 12)) / (exp r - 1) := by
    field_simp
    rw [hR]
    ring
  rw [key, abs_div, abs_of_pos hEpos, div_le_iff₀ hEpos]
  have hc0 : 0 < 1 - r / 2 + r ^ 2 / 12 := by nlinarith
  have hc1 : 1 - r / 2 + r ^ 2 / 12 ≤ 1 := by nlinarith
  have h45 : r ^ 5 ≤ r ^ 4 := pow_le_pow_of_le_one hr0.le hr1 (by norm_num)
  have h4 : 0 < r ^ 4 := by positivity
  have hnum : |(-(r ^ 4) / 24 + r ^ 5 / 72) + R * (1 - r / 2 + r ^ 2 / 12)| ≤ r ^ 4 := by
    calc |(-(r ^ 4) / 24 + r ^ 5 / 72) + R * (1 - r / 2 + r ^ 2 / 12)|
        ≤ |-(r ^ 4) / 24 + r ^ 5 / 72| + |R * (1 - r / 2 + r ^ 2 / 12)| := abs_add_le _ _
      _ ≤ r ^ 4 / 24 + r ^ 4 * (5 / 96) := by
          gcongr
          · rw [abs_le]
            constructor <;> nlinarith
          · rw [abs_mul, abs_of_pos hc0]
            calc |R| * (1 - r / 2 + r ^ 2 / 12) ≤ |R| * 1 := by gcongr
              _ ≤ r ^ 4 * (5 / 96) := by rw [mul_one]; exact hRb
      _ ≤ r ^ 4 := by nlinarith
  calc |(-(r ^ 4) / 24 + r ^ 5 / 72) + R * (1 - r / 2 + r ^ 2 / 12)| ≤ r ^ 4 := hnum
    _ = r ^ 3 * r := by ring
    _ ≤ r ^ 3 * (exp r - 1) := by gcongr

/-- **Small-mean expansion of the probability that a zero-truncated Poisson count is at least
two.** For `N` Poisson with mean `r`, `Pr(N ≥ 2 | N ≥ 1) = r / 2 - r ^ 2 / 12 + O(r ^ 3)` as `r`
tends to `0` through positive values, `r` ranging over the nonnegative reals. -/
theorem poissonMeasure_cond_real_Ici_two_sub_isBigO :
    (fun r : ℝ≥0 => Po(r)[|Ici 1].real (Ici 2) - ((r : ℝ) / 2 - (r : ℝ) ^ 2 / 12)) =O[𝓝[>] 0]
      fun r => (r : ℝ) ^ 3 := by
  refine IsBigO.of_bound 1 ?_
  have h1 : Iio (1 : ℝ≥0) ∈ 𝓝[>] (0 : ℝ≥0) := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)
  filter_upwards [self_mem_nhdsWithin, h1] with r (hr0 : 0 < r) (hr1 : r < 1)
  rw [poissonMeasure_cond_real_Ici_two hr0, Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_pow,
    abs_of_nonneg (NNReal.coe_nonneg r)]
  exact abs_one_sub_div_exp_sub_one_sub_le hr0 (le_of_lt (by exact_mod_cast hr1))

end ProbabilityTheory
