/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.GaussianErf

/-!
# Gaussian probabilities of open half-lines and intervals through the error function

For a Gaussian law `N(μ, v)` with variance `v ≠ 0`, every real `a` and every `b ≥ a`:

* the open half-line `(-∞, a)` has probability `(1 + erf ((a - μ) / √(2v))) / 2`;
* the open half-line `(a, ∞)` has probability `(1 - erf ((a - μ) / √(2v))) / 2`;
* the open interval `(a, b)` has probability `(erf ((b - μ) / √(2v)) - erf ((a - μ) / √(2v))) / 2`.

The error function tends to `-1` at `-∞`.

## Main results

* `tendsto_erf_atBot`.
* `gaussianReal_real_Iio_eq_erf`, `gaussianReal_real_Ioi_eq_erf`, `gaussianReal_real_Ioo_eq_erf`.

## References

* M. C. Wendl and R. K. Wilson, *Statistical aspects of discerning indel-type structural
  variation via DNA sequence alignment*, BMC Genomics 10 (2009), 359.
* L. Chen, C. Deng, M. H. Duong and T. A. Han, *On the number of equilibria of the
  replicator-mutator dynamics for noisy social dilemmas*, Chaos Solitons Fractals 180 (2024),
  114565 (preprint arXiv:2303.16558).
-/

@[expose] public section

open MeasureTheory Filter Topology Set Real
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-- **Limit of the error function at minus infinity.** `erf x → -1` as `x → -∞`.

Source: L. Chen, C. Deng, M. H. Duong and T. A. Han, *On the number of equilibria of the
replicator-mutator dynamics for noisy social dilemmas*, Chaos Solitons Fractals 180 (2024),
114565 (preprint arXiv:2303.16558), Section 3.2, proof of Lemma 1 (`erf z → ±1` as
`z → ±∞`). The proof here uses `erf (-x) = -erf x` and `erf x → 1` as `x → ∞`, which
M. C. Wendl and R. K. Wilson, *Statistical aspects of discerning indel-type structural variation
via DNA sequence alignment*, BMC Genomics 10 (2009), 359, Methods, Proof of Theorem 1, use. -/
theorem tendsto_erf_atBot : Tendsto erf atBot (𝓝 (-1)) := by
  have h := (tendsto_erf_atTop.comp tendsto_neg_atBot_atTop).neg
  refine h.congr fun x => ?_
  simp [erf_neg]

/-- **Gaussian probability of an open lower half-line.** Let `μ` and `a` be real numbers and
`v ≠ 0` a variance. The Gaussian law `N(μ, v)` gives the half-line `(-∞, a)` the probability
`(1 + erf ((a - μ) / √(2v))) / 2`. Chen et al. compute it for `T ~ N(T₀, σ²)` at their thresholds
`a = T₁` and `a = T₃`, and for `S ~ N(S₀, η²)` at `a = S₁`.

Source: L. Chen, C. Deng, M. H. Duong and T. A. Han, *On the number of equilibria of the
replicator-mutator dynamics for noisy social dilemmas*, Chaos Solitons Fractals 180 (2024),
114565 (preprint arXiv:2303.16558), Sections 3.3 and 4.2 (the probabilities `P(T < T₁)`,
`P(T < T₃)` and `P(S < S₁)`). The proof here uses the closed half-line `(-∞, a]`, which has the
same probability, as the law has no atoms. -/
theorem gaussianReal_real_Iio_eq_erf (μ a : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    (gaussianReal μ v).real (Iio a) = (1 + erf ((a - μ) / √(2 * (v : ℝ)))) / 2 := by
  have := nullSingletonClass_gaussianReal (μ := μ) hv
  have h := gaussianReal_real_Iic_eq_erf μ (a - μ) hv
  rw [show μ + (a - μ) = a by ring] at h
  rw [measureReal_congr Iio_ae_eq_Iic, h]

/-- **Gaussian probability of an open upper half-line.** Let `μ` and `a` be real numbers and
`v ≠ 0` a variance. The Gaussian law `N(μ, v)` gives the half-line `(a, ∞)` the probability
`(1 - erf ((a - μ) / √(2v))) / 2`. Chen et al. compute it for `T ~ N(T₀, σ²)` at their threshold
`a = T₃`, and for `S ~ N(S₀, η²)` at `a = -q T₀ / (1 - q)`.

Source: L. Chen, C. Deng, M. H. Duong and T. A. Han, *On the number of equilibria of the
replicator-mutator dynamics for noisy social dilemmas*, Chaos Solitons Fractals 180 (2024),
114565 (preprint arXiv:2303.16558), Sections 3.2 and 4.1 (the probabilities `P(T > T₃)` and
`P(S > -q T₀ / (1 - q))`). The proof here uses the closed half-line `[a, ∞)`, which has the same
probability, as the law has no atoms. -/
theorem gaussianReal_real_Ioi_eq_erf (μ a : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    (gaussianReal μ v).real (Ioi a) = (1 - erf ((a - μ) / √(2 * (v : ℝ)))) / 2 := by
  have := nullSingletonClass_gaussianReal (μ := μ) hv
  have h := gaussianReal_real_Ici_eq_erf μ (μ - a) hv
  rw [show μ - (μ - a) = a by ring] at h
  rw [measureReal_congr Ioi_ae_eq_Ici, h, show μ - a = -(a - μ) by ring, neg_div, erf_neg]
  ring

/-- **Gaussian probability of an open interval.** Let `μ` be a real number, `v ≠ 0` a variance
and `a ≤ b`. The Gaussian law `N(μ, v)` gives the interval `(a, b)` the probability
`(erf ((b - μ) / √(2v)) - erf ((a - μ) / √(2v))) / 2`. Chen et al. compute it for `T ~ N(T₀, σ²)`
on the interval `(T₂, T₃)` between their thresholds, and for `S ~ N(S₀, η²)` on
`(S₂, -q T₀ / (1 - q))`.

Source: L. Chen, C. Deng, M. H. Duong and T. A. Han, *On the number of equilibria of the
replicator-mutator dynamics for noisy social dilemmas*, Chaos Solitons Fractals 180 (2024),
114565 (preprint arXiv:2303.16558), Section 3.3, case (C3), and Section 4.2 (the probabilities
`P(T₂ < T < T₃)` and `P(S₂ < S < -q T₀ / (1 - q))`). The proof here subtracts the half-line
probabilities. -/
theorem gaussianReal_real_Ioo_eq_erf (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {a b : ℝ} (hab : a ≤ b) :
    (gaussianReal μ v).real (Ioo a b) =
      (erf ((b - μ) / √(2 * (v : ℝ))) - erf ((a - μ) / √(2 * (v : ℝ)))) / 2 := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · have hdisj : Disjoint (Iic a) (Ioo a b) :=
      Set.disjoint_left.mpr fun x hx hx' => (not_lt.mpr hx) hx'.1
    have h := measureReal_union₀ (μ := gaussianReal μ v) measurableSet_Ioo.nullMeasurableSet
      hdisj.aedisjoint
    rw [Iic_union_Ioo_eq_Iio hlt] at h
    have h1 := gaussianReal_real_Iio_eq_erf μ b hv
    have h2 := gaussianReal_real_Iic_eq_erf μ (a - μ) hv
    rw [show μ + (a - μ) = a by ring] at h2
    linarith

end ProbabilityTheory
