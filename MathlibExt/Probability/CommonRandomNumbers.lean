/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.CommonRandomNumbersVariance

/-!
# Variance of common random numbers

For two square-integrable real functions of a draw from a probability law and a positive
sample size, compare the variance of the mean of their paired differences with the variance
of the difference of two independent sample means of the same size. The paired design has
no larger variance exactly when the covariance of the two functions under the draw law is
nonnegative. In particular, this holds for two square-integrable observations that are
functions of the same linearly ordered input and monotone in the same direction.

## References

* Art B. Owen, *Monte Carlo Theory, Methods and Examples*, chapter 8, “Variance reduction”,
  §8.6, p. 17, equations (8.19)–(8.21) and the variance comparison.
  https://artowen.su.domains/mc/Ch-var-basic.pdf
* `MathlibExt.Probability.Stratification.variance_plainMean` supplies the i.i.d. mean variance.
-/

open MeasureTheory ProbabilityTheory

namespace MathlibExt.Probability

/-- **Variance of common random numbers.** Let `f` and `g` be square-integrable real
observations under a probability law $\mu$ and let $n \ge 1$. The mean of $f-g$ on one
sample of $n$ independent draws has variance $(\operatorname{Var} f+\operatorname{Var} g
-2\operatorname{Cov}(f,g))/n$. The difference of the means of $f$ and $g$ on two independent
samples of $n$ draws each has variance $(\operatorname{Var} f+\operatorname{Var} g)/n$.
The draws all have law $\mu$, and the variances and covariance on the right use $\mu$.
The first variance is at most the second exactly when $\operatorname{Cov}(f,g)\ge 0$.

On any probability space, if two real functions of a single linearly ordered input are
both nondecreasing or both nonincreasing, and the resulting observations are square-integrable,
then their covariance is nonnegative. No nonzero-variance assumption is required.

Source: Art B. Owen, *Monte Carlo Theory, Methods and Examples*, chapter 8, §8.6, p. 17,
equations (8.19)–(8.21), using covariance rather than the standardized correlation. -/
public theorem variance_common_random_numbers :
    (∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {f g : Ω → ℝ} {n : ℕ}, MemLp f 2 μ → MemLp g 2 μ → 0 < n →
      let ν := Measure.pi (fun _ : Fin n ↦ μ)
      let mean (h : Ω → ℝ) (x : Fin n → Ω) := (∑ i, h (x i)) / n
      let paired := Var[mean (fun x ↦ f x - g x); ν]
      let separate := Var[fun p ↦ mean f p.1 - mean g p.2; ν.prod ν]
      paired = (Var[f; μ] + Var[g; μ] - 2 * cov[f, g; μ]) / n ∧
        separate = (Var[f; μ] + Var[g; μ]) / n ∧ (paired ≤ separate ↔ 0 ≤ cov[f, g; μ])) ∧
    (∀ {Ω α : Type*} [MeasurableSpace Ω] [LinearOrder α] {μ : Measure Ω}
      [IsProbabilityMeasure μ] {U : Ω → α} {f g : α → ℝ},
      (Monotone f ∧ Monotone g ∨ Antitone f ∧ Antitone g) →
      MemLp (f ∘ U) 2 μ → MemLp (g ∘ U) 2 μ → 0 ≤ cov[f ∘ U, g ∘ U; μ]) := by
  exact ⟨fun hf hg hn ↦ variance_common_random_numbers_comparison hf hg hn,
    fun hm hf hg ↦ covariance_nonneg_of_same_monotonicity hm hf hg⟩

end MathlibExt.Probability
