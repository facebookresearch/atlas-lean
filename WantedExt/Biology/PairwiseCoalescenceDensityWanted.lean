/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.StableDistribution
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

/-! # Pairwise coalescence density under two-dimensional diffusion of ancestry -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace WantedExt.Biology.PairwiseCoalescenceDensityWanted

/-- Product density of a planar Gaussian with mean `a` and variance `v` per axis. -/
noncomputable def planarGaussianDensity (a : ℝ × ℝ) (v : ℝ≥0) (x : ℝ × ℝ) : ℝ :=
  gaussianPDFReal a.1 v x.1 * gaussianPDFReal a.2 v x.2

/-- The planar Gaussian density with mean `a` and variance `2σ²t` per axis
(`planarGaussianDensity a (2 * Real.toNNReal (σ ^ 2 * t))`), evaluated at the origin, times
`(∫⁻ x, ν t x).toReal`, the total mass of the local coalescence kernel at time `t` (`0` when
infinite). For `t ≤ 0` the variance is `0` and the value is `0`. This freezes the separation
density at the origin on the kernel, without discounting earlier coalescence. -/
noncomputable def firstOrderIntensity (a : ℝ × ℝ) (σ : ℝ)
    (ν : ℝ → ℝ × ℝ → ℝ≥0∞) (t : ℝ) : ℝ :=
  planarGaussianDensity a (2 * Real.toNNReal (σ ^ 2 * t)) (0, 0) *
    (∫⁻ x, ν t x).toReal

/-- The integral over positive times of the weight `w t` times the first-order intensity,
`∫⁻ t in Set.Ioi 0, w t * ENNReal.ofReal (firstOrderIntensity a σ ν t)`, a nonnegative
extended real that may be infinite. -/
noncomputable def weightedFirstOrderMass (a : ℝ × ℝ) (σ : ℝ)
    (ν : ℝ → ℝ × ℝ → ℝ≥0∞) (w : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ t in Set.Ioi (0 : ℝ), w t * ENNReal.ofReal (firstOrderIntensity a σ ν t)

/-- Pairwise coalescence under independent planar diffusion of ancestry. At every
positive time, the lineage displacements have independent Gaussian axes of variance
`σ²t`, and the two planar displacements are independent. These fixed-time hypotheses
are the consequences of independent planar Brownian motion needed here; no assumptions
on temporal correlations or sample paths are needed for this statement.

The separation has mean `a`, where `a.1² + a.2² = r²`, and variance `2σ²t` per axis.
Its product Gaussian density evaluates at the origin to
`exp (-r² / (4σ²t)) / (4πσ²t)`. For a measurable nonnegative local kernel of mass
`1 / (2 D_e(t))`, freezing that density at the origin gives the displayed first-order
coalescence intensity. This is an approximation convention, not an equality with the
unapproximated kernel integral or a normalized MRCA-time density. For constant positive
`D_e` and `r > 0`, the ratio to `1 / (8πD_eσ²t)` tends to one and the nonnegative
integral over positive time is infinite. Weighted integrals are defined as first-order
surrogates, including weights `exp (-2μt)` or `exp (-2Lt)` for positive `μ` or `L`;
no finiteness or error estimate for these surrogates is asserted. The large-time ratio,
divergent integral and weighted-mass identity are derived consequences stated here.

The Gaussian convolution prerequisite
`MathlibExt.Probability.StableDistribution.convPow_gaussianReal` applies with order two.

Source for the separation density at the origin, the local coalescence rate `1 / (2 D_e)`
and the first-order intensity: H. Ringbauer, G. Coop and N. H. Barton, "Inferring recent
demography from isolation by distance of long shared sequence blocks", Genetics 205 (2017),
1335–1351, https://doi.org/10.1534/genetics.116.196220, Equations 1 and 6 and Appendix A,
Equation A1. -/
public theorem_wanted pairwise_coalescence_density
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℝ × ℝ) (a : ℝ × ℝ) (r σ : ℝ)
    (hr : 0 ≤ r) (hσ : 0 < σ) (ha : a.1 ^ 2 + a.2 ^ 2 = r ^ 2)
    (hX : ∀ t : ℝ, 0 < t → HasLaw (X t)
      ((gaussianReal 0 (Real.toNNReal (σ ^ 2 * t))).prod
        (gaussianReal 0 (Real.toNNReal (σ ^ 2 * t)))) P)
    (hY : ∀ t : ℝ, 0 < t → HasLaw (Y t)
      ((gaussianReal 0 (Real.toNNReal (σ ^ 2 * t))).prod
        (gaussianReal 0 (Real.toNNReal (σ ^ 2 * t)))) P)
    (hIndep : ∀ t : ℝ, 0 < t → IndepFun (X t) (Y t) P)
    (D_e : ℝ → ℝ) (hD : ∀ t : ℝ, 0 < t → 0 < D_e t)
    (ν : ℝ → ℝ × ℝ → ℝ≥0∞)
    (hν : ∀ t : ℝ, 0 < t → Measurable (ν t))
    (hKernel : ∀ t : ℝ, 0 < t → ∫⁻ x, ν t x = ENNReal.ofReal (1 / (2 * D_e t))) :
    (∀ t : ℝ, 0 < t →
      HasLaw (fun ω => a + X t ω - Y t ω)
        ((gaussianReal a.1 (2 * Real.toNNReal (σ ^ 2 * t))).prod
          (gaussianReal a.2 (2 * Real.toNNReal (σ ^ 2 * t)))) P ∧
      (gaussianReal a.1 (2 * Real.toNNReal (σ ^ 2 * t))).prod
          (gaussianReal a.2 (2 * Real.toNNReal (σ ^ 2 * t))) =
        (volume : Measure (ℝ × ℝ)).withDensity
          (fun x => ENNReal.ofReal
            (planarGaussianDensity a (2 * Real.toNNReal (σ ^ 2 * t)) x)) ∧
      planarGaussianDensity a (2 * Real.toNNReal (σ ^ 2 * t)) (0, 0) =
        1 / (4 * Real.pi * σ ^ 2 * t) * Real.exp (-r ^ 2 / (4 * σ ^ 2 * t)) ∧
      firstOrderIntensity a σ ν t =
        1 / (2 * D_e t) * (1 / (4 * Real.pi * σ ^ 2 * t)) *
          Real.exp (-r ^ 2 / (4 * σ ^ 2 * t))) ∧
    (∀ D : ℝ, 0 < D → (∀ t : ℝ, 0 < t → D_e t = D) → 0 < r →
      Tendsto (fun t : ℝ => firstOrderIntensity a σ ν t /
        (1 / (8 * Real.pi * D * σ ^ 2 * t))) atTop (𝓝 1) ∧
      (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (firstOrderIntensity a σ ν t)) = ⊤) ∧
    (∀ w : ℝ → ℝ≥0∞, Measurable w →
      weightedFirstOrderMass a σ ν w =
        ∫⁻ t in Set.Ioi (0 : ℝ), w t * ENNReal.ofReal
          (1 / (2 * D_e t) * (1 / (4 * Real.pi * σ ^ 2 * t)) *
            Real.exp (-r ^ 2 / (4 * σ ^ 2 * t))))

end WantedExt.Biology.PairwiseCoalescenceDensityWanted
