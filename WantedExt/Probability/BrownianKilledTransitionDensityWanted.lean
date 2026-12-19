/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Kernel.Composition.Comp
public import MathlibExt.Probability.Process.BrownianStrongMarkovMapISupEqMapAbs

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal ProbabilityTheory

namespace WantedExt.Probability.BrownianKilledTransitionDensity

/-- **Killed density.** For real $b$, $x$, $y$ and time $t \ge 0$, the killed density at
$(b, t, x, y)$ is the centred Gaussian density of variance $t$ at $y - x$ minus the same density
at $2b - x - y$ (both terms are zero at $t = 0$).

Source: I. Karatzas and S. E. Shreve, [*Brownian Motion and Stochastic Calculus*][karatzas-shreve],
second edition, §2.8.B, p. 97.

[karatzas-shreve]: https://doi.org/10.1007/978-1-4612-0949-2 -/
public noncomputable def killedDensity (b : ℝ) (t : ℝ≥0) (x y : ℝ) : ℝ :=
  gaussianPDFReal 0 t (y - x) - gaussianPDFReal 0 t (2 * b - x - y)

/-- Brownian motion started at `x < b` and killed on first reaching `b` has surviving
transition density `killedDensity b t x`. The density
is strictly positive in the half-line, jointly continuous with zero boundary values and
joint limit zero at the corner `(b, b)`, and has mass equal to the survival probability
and to `2 * Φ ((b - x) / √t) - 1 < 1`, where `Φ` is the standard normal CDF. Its transition
measures form a sub-Markov kernel semigroup and satisfy the density Chapman–Kolmogorov
identity. All density statements are for positive times.

Here `B` is standard Brownian motion from zero and `x + B` is the process started at `x`.
We use a realization with every path continuous, as in the reflection principle, so its
running maximum on the compact time interval represents survival before the first hit.
Borel measurability is required for the target set. The kernel state space is `(-∞, b)`.

Sources: K. Siegrist, [*Standard Brownian Motion*][siegrist], “The Reflection Principle”
(path reflection after the first hit) and “Maximums and Hitting Times” (maximum law);
I. Karatzas and S. E. Shreve, [*Brownian Motion and Stochastic Calculus*][karatzas-shreve],
second edition, §2.8.A–B, pp. 95–97.

[siegrist]: https://www.randomservices.org/random/brown/Standard.html
[karatzas-shreve]: https://doi.org/10.1007/978-1-4612-0949-2 -/
public theorem_wanted killedTransitionDensity {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hcont : ∀ ω, Continuous fun t ↦ B t ω) (b : ℝ) :
    (∀ (t : ℝ≥0) (ht : 0 < t) (x : ℝ) (hx : x < b) (A : Set ℝ)
      (hA : MeasurableSet A) (hAb : A ⊆ Set.Iio b),
      P {ω | x + B t ω ∈ A ∧ (⨆ s : Set.Icc (0 : ℝ≥0) t, x + B s ω) < b} =
        ENNReal.ofReal (∫ y in A, killedDensity b t x y)) ∧
    (∀ (t : ℝ≥0) (ht : 0 < t) (x y : ℝ) (hx : x < b) (hy : y < b),
      0 < killedDensity b t x y) ∧
    (∀ (t : ℝ≥0) (ht : 0 < t),
      Continuous (fun xy : ℝ × ℝ ↦ killedDensity b t xy.1 xy.2) ∧
      (∀ x : ℝ, killedDensity b t x b = 0) ∧
      (∀ y : ℝ, killedDensity b t b y = 0) ∧
      Tendsto (fun xy : ℝ × ℝ ↦ killedDensity b t xy.1 xy.2) (nhds (b, b))
        (nhds 0)) ∧
    (∀ (t : ℝ≥0) (ht : 0 < t) (x : ℝ) (hx : x < b),
      IntegrableOn (killedDensity b t x) (Set.Iio b) ∧
      P {ω | (⨆ s : Set.Icc (0 : ℝ≥0) t, x + B s ω) < b} =
        ENNReal.ofReal (∫ y in Set.Iio b, killedDensity b t x y) ∧
      (∫ y in Set.Iio b, killedDensity b t x y) =
        2 * cdf (gaussianReal 0 1) ((b - x) / Real.sqrt (t : ℝ)) - 1 ∧
      (∫ y in Set.Iio b, killedDensity b t x y) < 1) ∧
    (∀ (s t : ℝ≥0) (hs : 0 < s) (ht : 0 < t) (x y : ℝ) (hx : x < b) (hy : y < b),
      IntegrableOn (fun z ↦ killedDensity b s x z * killedDensity b t z y)
        (Set.Iio b) ∧
      (∫ z in Set.Iio b, killedDensity b s x z * killedDensity b t z y) =
        killedDensity b (s + t) x y) ∧
    (∃ K : ℝ≥0 → Kernel (Set.Iio b) (Set.Iio b),
      (∀ (t : ℝ≥0) (ht : 0 < t) (x : Set.Iio b),
        (K t x).map (fun y : Set.Iio b ↦ (y : ℝ)) =
          (volume.restrict (Set.Iio b)).withDensity
            (fun y ↦ ENNReal.ofReal (killedDensity b t x y))) ∧
      (∀ (t : ℝ≥0) (ht : 0 < t) (x : Set.Iio b), K t x Set.univ ≤ 1) ∧
      (∀ (s t : ℝ≥0) (hs : 0 < s) (ht : 0 < t), K (s + t) = K t ∘ₖ K s))

end WantedExt.Probability.BrownianKilledTransitionDensity
