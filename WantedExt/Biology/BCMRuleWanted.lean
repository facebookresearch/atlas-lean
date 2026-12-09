/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Quadratic Bienenstock–Cooper–Munro sliding-threshold plasticity -/

@[expose] public section

namespace WantedExt.Biology.BCMRuleWanted

open MeasureTheory Matrix

/-- The linear postsynaptic response v = w · x = ∑ᵢ wᵢ xᵢ of a neuron with synaptic weight vector
w ∈ ℝⁿ to the input pattern x ∈ ℝⁿ. -/
def response {n : ℕ} (w x : Fin n → ℝ) : ℝ := w ⬝ᵥ x

/-- The quadratic BCM modification function φ(v, θ) = v (v − θ) of the postsynaptic response v and
the modification threshold θ. -/
def modification (v θ : ℝ) : ℝ := v * (v - θ)

/-- The quasi-steady BCM threshold E[(w · u)²] / v₀ for the weight vector w: the expectation under μ
of the squared response to the random input u, divided by the target activity scale v₀. -/
noncomputable def quasiSteadyThreshold {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) (u : Ω → Fin n → ℝ) (v₀ : ℝ) (w : Fin n → ℝ) : ℝ :=
  (∫ ω, (response w (u ω)) ^ 2 ∂μ) / v₀

/-- The averaged BCM weight drift (1/τw) E[φ(w · u, θ) u] for the weight vector w and the threshold
θ: the expectation under μ of the modification function at the response w · u times the input u,
divided by the weight time constant τw. -/
noncomputable def weightField {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) (u : Ω → Fin n → ℝ) (τw : ℝ) (w : Fin n → ℝ)
    (θ : ℝ) : Fin n → ℝ :=
  τw⁻¹ • ∫ ω, modification (response w (u ω)) θ • u ω ∂μ

/-- The averaged BCM threshold drift (−θ + E[(w · u)²] / v₀) / τθ for the weight vector w and the
threshold θ: the quasi-steady threshold minus θ, divided by the threshold time constant τθ. -/
noncomputable def thresholdField {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) (u : Ω → Fin n → ℝ) (τθ v₀ : ℝ) (w : Fin n → ℝ)
    (θ : ℝ) : ℝ :=
  (-θ + quasiSteadyThreshold μ u v₀ w) / τθ

/-- The curves w : ℝ → ℝⁿ and θ : ℝ → ℝ solve the averaged BCM system on [0, T): at every t in
[0, T), w has derivative (1/τw) E[φ(w(t) · u, θ(t)) u] and θ has derivative
(−θ(t) + E[(w(t) · u)²] / v₀) / τθ, both derivatives taken within [0, T), so one-sided at t = 0. -/
def IsBCMSolution {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) (u : Ω → Fin n → ℝ) (τw τθ v₀ T : ℝ)
    (w : ℝ → Fin n → ℝ) (θ : ℝ → ℝ) : Prop :=
  ∀ t ∈ Set.Ico 0 T,
    HasDerivWithinAt w (weightField μ u τw (w t) (θ t)) (Set.Ico 0 T) t ∧
      HasDerivWithinAt θ (thresholdField μ u τθ v₀ (w t) (θ t)) (Set.Ico 0 T) t

/-- The averaged quadratic Bienenstock–Cooper–Munro (BCM) model for a measurable random
input with finite fourth moments and positive time constants and target activity scale.
The modification function vanishes at zero and at the threshold, gives depression between
these values and potentiation above a positive threshold. The two expected drifts are
integrable and give the averaged weight and threshold equations. A solution starting at a
positive threshold retains a positive threshold throughout its interval of existence.

Finite fourth moments are expressed by `MemLp u 4 μ`; in finite dimension this is equivalent
to finite fourth moments of each input coordinate. The quasi-steady threshold is the
nonnegative second response moment divided by `v₀`. It is exactly the zero of the threshold
drift for a fixed weight. Scaling weights by `c > 1` scales the response by `c` and this
threshold by `c²`. This equilibrium identity represents the quasi-steady prescription in the
qualitative adiabatic regime; no singular-perturbation convergence or global existence is
asserted, and the quasi-steady threshold may be zero.

Sources: E. L. Bienenstock, L. N. Cooper, and P. W. Munro, "Theory for the development of neuron
selectivity: orientation specificity and binocular interaction in visual cortex", Journal of
Neuroscience 2(1) (1982), 32–48, https://doi.org/10.1523/JNEUROSCI.02-01-00032.1982;
N. Intrator and L. N. Cooper, "Objective function formulation of the BCM theory of visual
cortical plasticity: statistical connections, stability conditions", Neural Networks 5(1)
(1992), 3–17, https://doi.org/10.1016/S0893-6080(05)80003-6. -/
public theorem_wanted quadratic_bcm_properties {Ω : Type*} [MeasurableSpace Ω] (n : ℕ)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (u : Ω → Fin n → ℝ)
    (hu : Measurable u) (hu₄ : MemLp u 4 μ) (τw τθ v₀ : ℝ)
    (hτw : 0 < τw) (hτθ : 0 < τθ) (hv₀ : 0 < v₀) :
    (∀ v θ : ℝ, 0 < θ →
      modification 0 θ = 0 ∧ modification θ θ = 0 ∧
        (0 < v → v < θ → modification v θ < 0) ∧
        (θ < v → 0 < modification v θ)) ∧
    (∀ (w : Fin n → ℝ) (θ : ℝ),
      Integrable (fun ω => (response w (u ω)) ^ 2) μ ∧
        Integrable (fun ω => modification (response w (u ω)) θ • u ω) μ) ∧
    (∀ (w : Fin n → ℝ) (θ : ℝ),
      τw • weightField μ u τw w θ =
          ∫ ω, modification (response w (u ω)) θ • u ω ∂μ ∧
        τθ * thresholdField μ u τθ v₀ w θ =
          -θ + (∫ ω, (response w (u ω)) ^ 2 ∂μ) / v₀) ∧
    (∀ w : Fin n → ℝ, 0 ≤ ∫ ω, (response w (u ω)) ^ 2 ∂μ) ∧
    (∀ (T : ℝ), 0 < T → ∀ (w : ℝ → Fin n → ℝ) (θ : ℝ → ℝ),
      IsBCMSolution μ u τw τθ v₀ T w θ → 0 < θ 0 →
        ∀ t ∈ Set.Ico 0 T, 0 < θ t) ∧
    (∀ w : Fin n → ℝ,
      0 ≤ quasiSteadyThreshold μ u v₀ w ∧
        ∀ θ : ℝ, thresholdField μ u τθ v₀ w θ = 0 ↔
          θ = quasiSteadyThreshold μ u v₀ w) ∧
    (∀ (w : Fin n → ℝ) (c : ℝ), 1 < c →
      (∀ ω : Ω, response (c • w) (u ω) = c * response w (u ω)) ∧
        quasiSteadyThreshold μ u v₀ (c • w) = c ^ 2 * quasiSteadyThreshold μ u v₀ w)

end WantedExt.Biology.BCMRuleWanted
