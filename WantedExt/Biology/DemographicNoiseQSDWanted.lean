/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Ecology.DemographicNoise.Spectrum
public import WantedExt.Biology.AbsorbedDiffusionQuasiStationaryWanted
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-! # Quasi-stationary limits as demographic noise vanishes -/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction
open WantedExt.Biology.AbsorbedDiffusionQuasiStationaryWanted
open Domains.Biology.Ecology.DemographicNoise

@[expose] public section

namespace WantedExt.Biology.DemographicNoiseQSD

/-- The family of scalar diffusion laws at each demographic intensity, using the existing
absorbed continuous-path model in dimension one. Taking the sum of the two variances is the
martingale-problem formulation of the two independent noises in (2.1).

Source: Hening, Qi, Shen and Yi, [arXiv:2207.08883v2, equations (2.1), (2.3), and (2.4)](https://arxiv.org/abs/2207.08883v2).

The `Fin 1` representation reuses the existing absorbed-path and survival-law definitions. -/
structure DiffusionFamily (M : Coefficients) where
  /-- Absorbed path laws at each intensity and positive starting density. -/
  law : ℝ → orthant 1 → Measure (Path 1)
  /-- Each family is measurable in the starting point. -/
  measurable_law : ∀ ε, 0 ≤ ε → Measurable (law ε)
  /-- At each intensity the law solves the corresponding absorbed martingale problem. -/
  solves : ∀ ε, 0 ≤ ε → ∀ x,
    IsAbsorbedDiffusionLaw 1 (fun _ => variance M ε) (fun z _ => M.drift (z 0)) x (law ε x)

/-- The image of an interior law on the real line, by its scalar coordinate. There is
no added atom at zero.

Source: Hening, Qi, Shen and Yi, [arXiv:2207.08883v2, §4.3, proof of Theorem A](https://arxiv.org/abs/2207.08883v2). -/
noncomputable def onReal (μ : Measure (orthant 1)) : Measure ℝ :=
  μ.map (fun x => x.val 0)

/-- The parameter-indexed QSD, its smooth density, and the associated extinction rate.
The extinction rate is the lowest Dirichlet-form eigenvalue. Its exponential survival
identity refers to paths started with the QSD, not from each point separately.

Source: Hening, Qi, Shen and Yi, [arXiv:2207.08883v2, Definition 2.1, (2.2), and Lemma 3.4](https://arxiv.org/abs/2207.08883v2). -/
structure IsQSDData (M : Coefficients) (P : DiffusionFamily M) (ε : ℝ)
    (μ : Measure (orthant 1)) (u : ℝ → ℝ) : Prop where
  /-- A probability measure fixed by conditioning on survival. -/
  qsd : IsQSD 1 (P.law ε) μ
  /-- It is the only QSD on the interior. -/
  unique : ∀ ν, IsQSD 1 (P.law ε) ν → ν = μ
  /-- The density is positive on the interior. -/
  density_pos : ∀ x > 0, 0 < u x
  /-- It is twice continuously differentiable in the interior. -/
  density_smooth : ContDiffOn ℝ 2 u (Ioi 0)
  /-- The density represents the interior law. -/
  density : onReal μ = (volume.restrict (Ioi 0)).withDensity (fun x => ENNReal.ofReal (u x))
  /-- The principal eigenvalue is positive. -/
  rate_pos : 0 < principalRate M ε
  /-- The killed law under the QSD has exponential survival. -/
  survival : ∀ t : ℝ≥0, killedLaw 1 (P.law ε) μ t univ =
    ENNReal.ofReal (Real.exp (-principalRate M ε * (t : ℝ)))
  /-- The forward eigen-equation for the positive density. -/
  eigen : ∀ x > 0, forwardGenerator M ε u x = -principalRate M ε * u x

/-- The diffusion is absorbed in finite time at every positive demographic intensity.
For all sufficiently small positive intensities it has the unique smooth QSD of Lemma 3.4.

Source: Hening, Qi, Shen and Yi, [arXiv:2207.08883v2, §2 and Lemma 3.4](https://arxiv.org/abs/2207.08883v2).

The absorption clause extends §2's small-intensity convention to each fixed `ε > 0`.
Boundedness of `a / σ²` on a tail preserves the dissipative scale criterion there,
and the linear behavior `αε(x) ∼ ε² a′(0) x` makes zero accessible. The QSD clause
retains the small-intensity scope of Lemma 3.4. -/
theorem_wanted absorption_and_qsd (M : Coefficients) (hM : Hypotheses M) (P : DiffusionFamily M) :
    (∀ ε > 0, ∀ x, ∀ᵐ ω ∂P.law ε x, extinctionTime 1 ω < ⊤) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ μ u, IsQSDData M P ε μ u

/-- In the positive-invasion, interior-nondegenerate regime, the principal extinction
rate tends to zero as demographic noise vanishes.

Source: Hening, Qi, Shen and Yi, [arXiv:2207.08883v2, Theorem B(2), Theorem 5.1](https://arxiv.org/abs/2207.08883v2).

This uses the positive-invasion upper bound, not Theorem 4.1's unconditional limit.
In (4.2), the unconditional expectation contains the contribution of absorbed paths
when the test does not vanish at zero. In a negative-invasion logistic example the
Rayleigh quotient in §3.1 is bounded below uniformly in the demographic intensity. -/
theorem_wanted extinction_rate_tendsto_zero (M : Coefficients) (hM : Hypotheses M)
    (hσ : InteriorNondegenerate M) (hpos : 0 < invasionRate M) :
    Tendsto (principalRate M) (𝓝[>] 0) (𝓝 0)

/-- The environmental diffusion does not hit zero from an interior start. With negative
invasion rate it nevertheless tends to zero almost surely. This uses interior nondegeneracy
as in the source's environmental analysis.

Source: Hening, Qi, Shen and Yi, [arXiv:2207.08883v2, Proposition 3.1 and §3.4](https://arxiv.org/abs/2207.08883v2).

Nonvanishing of `σ` throughout the interior is not stated in printed (H), but the analysis
uses it; a positive common zero of `b` and `σ` can give a stationary population there. -/
theorem_wanted environmental_negative_invasion (M : Coefficients) (hM : Hypotheses M)
    (hσ : InteriorNondegenerate M) (P : DiffusionFamily M) (hneg : invasionRate M < 0) :
    ∀ x, ∀ᵐ ω ∂P.law 0 x, extinctionTime 1 ω = ⊤ ∧
      Tendsto (fun t : ℝ≥0 => ω t 0) atTop (𝓝 0)

/-- When the invasion rate is negative, bounded continuous tests on the closed half-line
that vanish at zero have expectations tending to zero under the QSDs. The limit is at the
extinction boundary, not an interior stationary law.

Source: Hening, Qi, Shen and Yi, [arXiv:2207.08883v2, Theorem A(1) and §4.3](https://arxiv.org/abs/2207.08883v2).

The interior nondegeneracy is explicit because the printed proof invokes Proposition 3.1
for the environmental diffusion, whose conclusion does not follow from printed (H) alone. -/
theorem_wanted qsd_collapses_at_zero (M : Coefficients) (hM : Hypotheses M)
    (hσ : InteriorNondegenerate M) (P : DiffusionFamily M) (hneg : invasionRate M < 0)
    (μ : ℝ → Measure (orthant 1)) (u : ℝ → ℝ → ℝ)
    (hQ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsQSDData M P ε (μ ε) (u ε))
    (f : Ici (0 : ℝ) →ᵇ ℝ) (hf : f ⟨0, le_rfl⟩ = 0) :
    Tendsto (fun ε => ∫ x, f ⟨x.val 0, (x.property 0).le⟩ ∂μ ε) (𝓝[>] 0) (𝓝 0)

/-- When the invasion rate is positive, the environmental diffusion has a unique interior
stationary probability law given by the normalized Gibbs density. The small-demographic-noise
QSDs converge weakly to it, and the densities and their first two derivatives converge
uniformly on every compact subset of the interior.

Source: Hening, Qi, Shen and Yi, [arXiv:2207.08883v2, Proposition 3.1 and Theorem A(2)](https://arxiv.org/abs/2207.08883v2).

The source's Gibbs formula and local `C²` argument require nonvanishing environmental
amplitude on the whole interior; this is not stated in printed (H). -/
theorem_wanted qsd_persistent_limit (M : Coefficients) (hM : Hypotheses M)
    (hσ : InteriorNondegenerate M) (P : DiffusionFamily M) (hpos : 0 < invasionRate M)
    (μ : ℝ → Measure (orthant 1)) (u : ℝ → ℝ → ℝ)
    (hQ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsQSDData M P ε (μ ε) (u ε)) :
    IntegrableOn (gibbsDensity M 0) (Ioi 0) ∧
    ContDiffOn ℝ 2 (normalizedGibbs M) (Ioi 0) ∧
    (∀ x > 0, 0 < normalizedGibbs M x) ∧
    ∃ ν : Measure (orthant 1), IsProbabilityMeasure ν ∧ onReal ν = gibbsLaw M ∧
      (∀ t : ℝ≥0, killedLaw 1 (P.law 0) ν t = ν) ∧
      (∀ ν' : Measure (orthant 1), IsProbabilityMeasure ν' →
        (∀ t : ℝ≥0, killedLaw 1 (P.law 0) ν' t = ν') → ν' = ν) ∧
      (∀ f : orthant 1 →ᵇ ℝ, Tendsto (fun ε => ∫ x, f x ∂μ ε) (𝓝[>] 0) (𝓝 (∫ x, f x ∂ν))) ∧
      ∀ (K : Set ℝ), IsCompact K → K ⊆ Ioi 0 → ∀ k : ℕ, k ≤ 2 →
        TendstoUniformlyOn (fun ε => iteratedDeriv k (u ε))
          (iteratedDeriv k (normalizedGibbs M)) (𝓝[>] 0) K

end WantedExt.Biology.DemographicNoiseQSD
