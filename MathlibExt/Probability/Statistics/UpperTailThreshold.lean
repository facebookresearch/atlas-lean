/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Binomial

/-!
# Upper-tail thresholds of a count law

A one-sided test on a count calls an effect when the count exceeds a threshold read off the null
law. Taking the least threshold whose upper tail is within the allowed level gives a test whose
false-positive probability is at most that level.

For a binomial null the threshold always exists, because the tail above the number of trials is
empty. This is the calibration behind the test for virally infected cells under ambient
contamination, where the null count of viral transcripts in an uninfected cell is binomial.

## Main results

* `upperThreshold`: the least `t` whose upper tail has mass at most the level.
* `measureReal_gt_upperThreshold_le`: the false-positive guarantee, when some threshold works.
* `binomial_measureReal_gt_upperThreshold_le`: the guarantee for a binomial null at any
  nonnegative level.

## References

* D. Kotliar, A. E. Lin, J. Logue et al., *Single-cell profiling of Ebola virus disease in vivo
  reveals viral and host dynamics*, Cell 183 (2020), 1383–1401, STAR Methods, "Detection of EBOV
  infected cells".
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal unitInterval

namespace ProbabilityTheory

/-- The least count whose strict upper tail carries mass at most `f` under `μ`. A one-sided test
at level `f` calls an effect when the observed count exceeds this threshold. When no count works
this is `0` by the convention for an empty infimum, so the guarantee below is stated under the
hypothesis that some count works. -/
def upperThreshold (μ : Measure ℕ) (f : ℝ) : ℕ :=
  sInf {t : ℕ | μ.real {k | t < k} ≤ f}

/-- **False-positive guarantee.** If some count has upper tail at most `f`, then the upper tail
above `upperThreshold μ f` is at most `f`: calling an effect when the count exceeds the threshold
is wrong with probability at most `f` under the null law `μ`. -/
theorem measureReal_gt_upperThreshold_le {μ : Measure ℕ} {f : ℝ}
    (h : ∃ t : ℕ, μ.real {k | t < k} ≤ f) :
    μ.real {k | upperThreshold μ f < k} ≤ f :=
  Nat.sInf_mem (s := {t : ℕ | μ.real {k | t < k} ≤ f}) h

/-- The upper tail of a binomial law above its number of trials is empty, so it has no mass. -/
theorem binomial_measureReal_gt_trials (n : ℕ) (p : I) :
    (binomial n p).real {k | n < k} = 0 := by
  have hae : ∀ᵐ k ∂(binomial n p), k ≤ n :=
    ae_le_of_hasLaw_binomial (X := id) HasLaw.id
  have : {k | n < k} =ᵐ[binomial n p] (∅ : Set ℕ) := by
    filter_upwards [hae] with k hk
    simp [Nat.not_lt.2 hk]
  rw [measureReal_congr this, measureReal_empty]

/-- The threshold of a binomial null is at most the number of trials, for every nonnegative
level. -/
theorem binomial_upperThreshold_le (n : ℕ) (p : I) {f : ℝ} (hf : 0 ≤ f) :
    upperThreshold (binomial n p) f ≤ n :=
  Nat.sInf_le (by simpa [binomial_measureReal_gt_trials n p] using hf)

/-- **The binomial test is calibrated.** Under a binomial null with `n` trials and success
probability `p`, calling an effect when the count exceeds `upperThreshold` has false-positive
probability at most `f`, for every level `f ≥ 0`.

For the detection of infected cells this is the null model `Binomial (N, E * A)` of the viral
count of an uninfected cell, with `N` its transcripts, `E` the viral share of ambient RNA and `A`
its ambient fraction.

Source: D. Kotliar, A. E. Lin, J. Logue et al., *Single-cell profiling of Ebola virus disease in
vivo reveals viral and host dynamics*, Cell 183 (2020), 1383–1401, STAR Methods, "Detection of
EBOV infected cells". -/
theorem binomial_measureReal_gt_upperThreshold_le (n : ℕ) (p : I) {f : ℝ} (hf : 0 ≤ f) :
    (binomial n p).real {k | upperThreshold (binomial n p) f < k} ≤ f :=
  measureReal_gt_upperThreshold_le
    ⟨n, by simpa [binomial_measureReal_gt_trials n p] using hf⟩

end ProbabilityTheory
