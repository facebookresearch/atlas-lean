/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import WantedExt.Biology.Neuroscience.SiegertFormulaWanted
public import WantedExt.Biology.PopulationFokkerPlanckWanted
public import Mathlib.Logic.Function.Defs

@[expose] public section

namespace WantedExt.Biology.RicciardiTransferWanted

open MeasureTheory ProbabilityTheory Set Filter Topology Real
open WantedExt.Biology.Neuroscience.SiegertFormulaWanted
open WantedExt.Biology.PopulationFokkerPlanckWanted
open scoped NNReal ContDiff

/-- Ricciardi's population transfer function
`(tref + τ √π ∫_{(Vr - VL - μ)/σ}^{(θ - VL - μ)/σ} e^{u²} (1 + erf u) du)⁻¹`
(Deco et al. 2008, Eq. 31), the stationary rate for membrane time constant `τ`, leak `VL`,
threshold `θ`, reset `Vr`, refractory period `tref` and input mean `μ` and noise `σ`.
It is the source's rate for `τ > 0`, `σ > 0` and `Vr < θ`. Lean's convention gives `0`
where the bracket vanishes. -/
noncomputable def ricciardiTransfer (τ VL θ Vr tref μ σ : ℝ) : ℝ :=
  (tref + siegertTime τ (VL + μ) σ Vr θ)⁻¹

/-- Classical stationary absorbing/reset Fokker–Planck conditions: nonnegative rate `q`,
density nonnegative below threshold, continuous up to threshold, `C²` away from reset with
a left threshold derivative, integrable density and first moment, vanishing lower tails,
flux zero below reset and `q` above reset, `p θ = 0` with flux `q` at `θ`, and
normalisation `∫_{v < θ} p + q * tref = 1`. -/
structure IsStationaryPopulation (τ VL θ Vr tref μ σ q : ℝ) (p : ℝ → ℝ) : Prop where
  rate_nonneg : 0 ≤ q
  density_nonneg : ∀ v ∈ Iio θ, 0 ≤ p v
  continuous : ContinuousOn p (Iic θ)
  smooth : ContDiffOn ℝ 2 p (Iio θ \ {Vr})
  threshold_diff : DifferentiableWithinAt ℝ p (Iic θ) θ
  absorbing : p θ = 0
  integrable : IntegrableOn p (Iio θ)
  first_moment : IntegrableOn (fun v => v * p v) (Iio θ)
  lower_tail : Tendsto p atBot (𝓝 0) ∧ Tendsto (fun v => v * p v) atBot (𝓝 0)
  flux : ∀ v, v < θ → v ≠ Vr →
    populationFlux τ VL θ μ σ p v = if Vr < v then q else 0
  threshold_flux : populationFlux τ VL θ μ σ p θ = q
  normalization : (∫ v in Iio θ, p v) + q * tref = 1

/-- Ricciardi's population transfer function and the self-consistent stationary rates of
the independent-neuron mean-field/diffusion model. For positive membrane time constant and
noise, reset below threshold and nonnegative refractory period, the normalized classical
stationary Fokker–Planck population has exactly the rate given by the Ricciardi integral.
The rate is positive, bounded by the reciprocal refractory period when that period is
positive, and strictly increasing in mean drive. Its reciprocal minus the refractory period
equals `siegertTime τ (VL + μ) σ Vr θ` and the mean first-passage time of the OU voltage
started at `Vr`, with equilibrium mean `VL + μ` and threshold `θ`. Explicitly, for every
probability measure and every continuous-path OU process started at zero with rate `1 / τ`
and noise amplitude `σ / √τ`, the imported `firingTime` is almost surely finite,
`firingTimeValue` is integrable, and its expectation is `1 / φ μ - tref`. These are the
process and path hypotheses of `integral_firingTime`, specialized to mean `VL + μ` and
initial voltage `Vr`. Deco et al. state the rate formula, the stationary solution and the
self-consistency and relaxation equations (Eqs. 29–33); they do not prove strict monotonicity
in `μ`. Positivity and the `1 / tref` bound can be read off Eq. 31.

For finitely many populations, input statistics are functions of the population rates.
Stationary populations are exactly the solutions of the self-consistency equations, exactly
the fixed points of their transfer map, and exactly the zeros of the relaxation vector field
`(-Qᵢ + φᵢ(Q)) / κᵢ`, for positive relaxation time constants `κᵢ`. Noise positivity is required
at the candidate state. These are equilibrium equivalences, with no assertion of convergence
or of stability of the full spiking network.

The classical stationary specialization explicitly includes absorbing and reset flux
conditions, continuity at reset, spatial regularity away from reset, integrable density and
first moment, vanishing lower tails, and active-plus-refractory mass one.

Sources: G. Deco, V. K. Jirsa, P. A. Robinson, M. Breakspear and K. Friston,
"The dynamic brain: from spiking neurons to neural masses and cortical fields",
PLoS Computational Biology 4(8) (2008), e1000092, "The mean-field model", Equations 29–33,
https://doi.org/10.1371/journal.pcbi.1000092;
N. Brunel and V. Hakim, "Fast global oscillations in networks of integrate-and-fire neurons
with low firing rates", Neural Computation 11 (1999), 1621–1671,
https://doi.org/10.1162/089976699300016179. -/
public theorem_wanted stationaryRate_eq_ricciardiTransfer
    (τ VL θ Vr tref μ σ : ℝ) (hτ : 0 < τ) (hreset : Vr < θ)
    (href : 0 ≤ tref) (hσ : 0 < σ) :
    let φ := fun m : ℝ => ricciardiTransfer τ VL θ Vr tref m σ
    φ μ = (tref + τ * √π *
      ∫ u in (Vr - VL - μ) / σ..(θ - VL - μ) / σ,
        exp (u ^ 2) * (1 + erf u))⁻¹ ∧
    (∀ q : ℝ, (∃ p : ℝ → ℝ, IsStationaryPopulation τ VL θ Vr tref μ σ q p) ↔
      q = φ μ) ∧
    0 < φ μ ∧
    (0 < tref → φ μ ≤ 1 / tref) ∧
    StrictMono φ ∧
    (1 / φ μ - tref = siegertTime τ (VL + μ) σ Vr θ) ∧
    (∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ℝ≥0 → Ω → ℝ)
      (hX : IsOrnsteinUhlenbeckFromZero (1 / τ) (σ / √τ) X P)
      (hcont : ∀ sample, Continuous fun t => X t sample),
      (∀ᵐ sample ∂P, firingTime τ (VL + μ) Vr θ X sample ≠ ⊤) ∧
      Integrable (firingTimeValue τ (VL + μ) Vr θ X) P ∧
      (∫ sample, firingTimeValue τ (VL + μ) Vr θ X sample ∂P) = 1 / φ μ - tref) ∧
    (∀ (P : ℕ) (τs VLs θs Vrs refs κs : Fin P → ℝ)
      (μs σs : (Fin P → ℝ) → Fin P → ℝ)
      (hτs : ∀ i, 0 < τs i) (hresets : ∀ i, Vrs i < θs i)
      (hrefs : ∀ i, 0 ≤ refs i) (hκs : ∀ i, 0 < κs i)
      (Q : Fin P → ℝ) (hσs : ∀ i, 0 < σs Q i),
      let F := fun R : Fin P → ℝ => fun i =>
        ricciardiTransfer (τs i) (VLs i) (θs i) (Vrs i) (refs i) (μs R i) (σs R i)
      let relaxation := fun R : Fin P → ℝ => fun i => (-R i + F R i) / κs i
      ((∀ i, ∃ p : ℝ → ℝ,
          IsStationaryPopulation (τs i) (VLs i) (θs i) (Vrs i) (refs i)
            (μs Q i) (σs Q i) (Q i) p) ↔ ∀ i, Q i = F Q i) ∧
      ((∀ i, Q i = F Q i) ↔ Function.IsFixedPt F Q) ∧
      (Function.IsFixedPt F Q ↔ relaxation Q = 0))

end WantedExt.Biology.RicciardiTransferWanted
