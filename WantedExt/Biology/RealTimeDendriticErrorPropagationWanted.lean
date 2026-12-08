/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import WantedExt.Analysis.EulerLagrangeWanted
public import WantedExt.Biology.NeuronalLeastActionWanted
import all WantedExt.Biology.NeuronalLeastActionWanted
public import Mathlib

@[expose] public section

namespace WantedExt.Biology.RealTimeDendriticErrorPropagationWanted

open MeasureTheory Filter Topology
open scoped ContDiff
open WantedExt.Biology.NeuronalLeastActionWanted

/-- Input and recurrent synapses, indexed separately in a single weight matrix. -/
abbrev Weights (n m : ℕ) := Matrix (Fin n) (Fin m ⊕ Fin n) ℝ

/-- Replace the synaptic weights and nudging strength, leaving external signals fixed. -/
def networkAt {n m : ℕ} (M : Network n m) (β : ℝ) (W : Weights n m) : Network n m :=
  { M with
    inputWeights := fun i j => W i (Sum.inl j)
    recurrentWeights := fun i j => W i (Sum.inr j)
    beta := β }

/-- The filtered presynaptic rate of an input or recurrent neuron. -/
def presynapticRate {n m : ℕ} (M : Network n m) (v : Fin n → ℝ)
    (t : ℝ) : Fin m ⊕ Fin n → ℝ :=
  Sum.elim (fun j => M.transfer (M.inputVoltage t j)) (fun j => M.transfer (v j))

/-- The local dendritic-error outer product, whose learning-rate multiple is `dot W`. -/
noncomputable def localUpdate {n m : ℕ} (M : Network n m) (v : Fin n → ℝ)
    (t : ℝ) : Weights n m :=
  fun i j => mismatch M t v i * presynapticRate M v t j

/-- The output cost; `lagrangian (networkAt M 0 W)` is the mismatch energy. -/
noncomputable def outputCost {n m : ℕ} (M : Network n m) (t : ℝ)
    (v : Fin n → ℝ) : ℝ :=
  (∑ i ∈ M.outputs, (M.targetVoltage t i - v i) ^ 2) / 2

/-- A weight derivative evaluated on a single-synapse perturbation. Composing the objective
with the voltage response before applying this definition gives a total derivative. -/
noncomputable def weightDerivative {n m : ℕ} (f : Weights n m → ℝ)
    (W : Weights n m) (i : Fin n) (j : Fin m ⊕ Fin n) : ℝ :=
  fderiv ℝ f W (Matrix.single i j 1)

/-- Causal exponential filtering of an input encoded as a difference of measures. The closed
interval fixes the right-continuous convention at atoms. The input `(Measure.dirac s₀, 0)`
gives `exp (-(t - s₀) / tau) / tau` for `s₀ ≤ t`, and zero otherwise. -/
def IsFilteredInput (tau : ℝ) (μ : Measure ℝ × Measure ℝ) (r : ℝ → ℝ) : Prop :=
  LocallyIntegrable r ∧
  (∀ t, IntegrableOn (fun s => Real.exp (-(t - s) / tau)) (Set.Iic t) μ.1 ∧
    IntegrableOn (fun s => Real.exp (-(t - s) / tau)) (Set.Iic t) μ.2) ∧
  ∀ t, r t = ((∫ s in Set.Iic t, Real.exp (-(t - s) / tau) ∂μ.1) -
    (∫ s in Set.Iic t, Real.exp (-(t - s) / tau) ∂μ.2)) / tau

/-- Distributional voltage dynamics, with measure-valued input rates and independent
unfiltered recurrent-rate and dendritic-error functionals acting on smooth test functions. -/
def WeakVoltageDynamics {n m : ℕ} (M : Network n m) (μ : Fin m → Measure ℝ × Measure ℝ)
    (rNet e : Fin n → (ℝ → ℝ) → ℝ) (u : ℝ → Fin n → ℝ) : Prop :=
  ∀ (i : Fin n) (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
    -M.tau * (∫ t, u t i * deriv φ t) =
      -(∫ t, u t i * φ t) +
      (∑ j, M.inputWeights i j * ((∫ t, φ t ∂(μ j).1) - (∫ t, φ t ∂(μ j).2))) +
      (∑ j, M.recurrentWeights i j * rNet j φ) + e i φ

/-- **Real-time dendritic error propagation (rt-DeEP) as gradient descent.** A finite network
may have arbitrary recurrent connectivity. On a nonempty open weight domain, let `u β W t` be a
chosen
instantaneous voltage-response branch, differentiable in weights. The transfer function is
`C²` in voltage. The free branch solves `u = W * bar r`; the response is right-differentiable
in nudging at zero and converges at infinite nudging to a weight-differentiable branch whose
output voltages equal the targets. These explicit branch and limit hypotheses make the total
derivatives and the free and clamped objectives in the source precise; uniqueness of a global
recurrent network map is not asserted.

The least-action error dynamics are expressed using the prerequisite voltage gradient:
`dot g = -g / tau`. No prerequisite wanted theorem is assumed. At finite reference time `t₀`,
`g_i(t) = g_i(t₀) * exp (-(t - t₀) / tau)`, and the local update equals minus the total
Lagrangian derivative plus the contraction of this residual with the weight-response
Jacobian. Initialization at negative infinity is the causal boundary condition
`exp (t / tau) * g_i(t) → 0`. It removes the transient and gives the error recursion and,
for every nonnegative nudging strength, `bar e * bar rᵀ = -dL/dW`. Multiplication by a learning
rate `eta` therefore identifies `dot W = eta * bar e * bar rᵀ` with gradient descent.

At strong nudging the hidden-neuron mismatch-energy gradients vanish at the clamped branch,
and the fixed outputs have zero weight-response derivative. The outer product therefore tends
to minus the total mismatch-energy derivative through this branch; at weak nudging its `1 / beta`
multiple tends, from positive
nudging strengths, to minus the total output-cost derivative through the free branch.
All objectives are composed with their voltage-response maps before differentiation.

Filtered rates, voltages and targets need only be locally integrable. Input rates are encoded as
`transfer (inputVoltage t j)` and are causal exponential convolutions of differences of
measures; signed Dirac inputs are permitted whenever this encoding and the response hypotheses hold.
Targets may
have steps, with their values at jumps included in the chosen response branch. The voltage
equation uses independent unfiltered recurrent-rate and dendritic-error functionals, related
to their filtered signals by `1 + tau * d/dt` on smooth compactly supported test functions.
It is stated distributionally, so no classical time differentiability of voltages,
input rates or targets is imposed; only the error-gradient equation has a classical derivative.

Source: W. Senn, D. Dold, A. F. Kungl, B. Ellenberger, J. Jordan, Y. Bengio, J. Sacramento,
and M. A. Petrovici, "A neuronal least-action principle for real-time learning in cortical
circuits", eLife 12 (2024), RP89674, Results, Eq. (8), Theorem 1, and Methods, "Proving
Theorem 1", https://doi.org/10.7554/eLife.89674. -/
public theorem_wanted real_time_dendritic_error_propagation
    {n m : ℕ} (M : Network n m) (Ω : Set (Weights n m))
    (u : ℝ → Weights n m → ℝ → Fin n → ℝ)
    (uClamped : Weights n m → ℝ → Fin n → ℝ)
    (μ : Fin m → Measure ℝ × Measure ℝ)
    (rNet e : ℝ → Weights n m → Fin n → (ℝ → ℝ) → ℝ)
    (hTau : 0 < M.tau) (hDomain : IsOpen Ω) (hNonempty : Ω.Nonempty)
    (hTransfer : ContDiff ℝ 2 M.transfer)
    (hInput : ∀ j, IsFilteredInput M.tau (μ j)
      (fun t => M.transfer (M.inputVoltage t j)))
    (hTarget : ∀ i, LocallyIntegrable (fun t => M.targetVoltage t i))
    (hTime : ∀ β, 0 ≤ β → ∀ W ∈ Ω, ∀ i,
      LocallyIntegrable (fun t => u β W t i) ∧
      LocallyIntegrable (fun t => M.transfer (u β W t i)))
    (hRateFilter : ∀ β, 0 ≤ β → ∀ W ∈ Ω, ∀ (j : Fin n) (φ : ℝ → ℝ),
      ContDiff ℝ ∞ φ → HasCompactSupport φ →
      rNet β W j φ = (∫ t, M.transfer (u β W t j) * φ t) -
        M.tau * (∫ t, M.transfer (u β W t j) * deriv φ t))
    (hErrorFilter : ∀ β, 0 ≤ β → ∀ W ∈ Ω, ∀ (i : Fin n) (φ : ℝ → ℝ),
      ContDiff ℝ ∞ φ → HasCompactSupport φ →
      e β W i φ = (∫ t, mismatch (networkAt M β W) t (u β W t) i * φ t) -
        M.tau * (∫ t, mismatch (networkAt M β W) t (u β W t) i * deriv φ t))
    (hWeights : ∀ β, 0 ≤ β → ∀ W ∈ Ω, ∀ t,
      DifferentiableAt ℝ (fun V => u β V t) W)
    (hErrorDynamics : ∀ β, 0 ≤ β → ∀ W ∈ Ω, ∀ i t,
      HasDerivAt (fun s => gradient (networkAt M β W) (u β W) s i)
        (-gradient (networkAt M β W) (u β W) t i / M.tau) t)
    (hFree : ∀ W ∈ Ω, ∀ t i, mismatch (networkAt M 0 W) t (u 0 W t) i = 0)
    (hWeak : ∀ W ∈ Ω, ∀ t,
      DifferentiableWithinAt ℝ (fun β => u β W t) (Set.Ici 0) 0)
    (hStrong : ∀ W ∈ Ω, ∀ t,
      Tendsto (fun β => u β W t) atTop (𝓝 (uClamped W t)))
    (hClampedWeights : ∀ W ∈ Ω, ∀ t,
      DifferentiableAt ℝ (fun V => uClamped V t) W)
    (hClampedOutputs : ∀ W ∈ Ω, ∀ t i, i ∈ M.outputs →
      uClamped W t i = M.targetVoltage t i) :
    (∀ β, 0 ≤ β → ∀ W ∈ Ω,
      WeakVoltageDynamics (networkAt M β W) μ (rNet β W) (e β W) (u β W)) ∧
    (∀ β, 0 ≤ β → ∀ W ∈ Ω, ∀ (t₀ t : ℝ) (i : Fin n),
      errorResidual (networkAt M β W) (u β W) t i =
        gradient (networkAt M β W) (u β W) t i ∧
      gradient (networkAt M β W) (u β W) t i =
        gradient (networkAt M β W) (u β W) t₀ i * Real.exp (-(t - t₀) / M.tau)) ∧
    (∀ β, 0 ≤ β → ∀ W ∈ Ω, ∀ (t₀ t : ℝ) (i : Fin n) (j : Fin m ⊕ Fin n),
      localUpdate (networkAt M β W) (u β W t) t i j =
        -weightDerivative (fun V => lagrangian (networkAt M β V) t (u β V t)) W i j +
        ∑ k, (gradient (networkAt M β W) (u β W) t₀ k *
          Real.exp (-(t - t₀) / M.tau)) *
          (fderiv ℝ (fun V => u β V t) W (Matrix.single i j 1)) k) ∧
    ((∀ β, 0 ≤ β → ∀ W ∈ Ω, ∀ i,
      Tendsto (fun t => Real.exp (t / M.tau) *
        gradient (networkAt M β W) (u β W) t i) atBot (𝓝 0)) →
      (∀ β, 0 ≤ β → ∀ W ∈ Ω, ∀ t i,
        gradient (networkAt M β W) (u β W) t i = 0 ∧
        errorResidual (networkAt M β W) (u β W) t i = 0) ∧
      (∀ β, 0 ≤ β → ∀ W ∈ Ω, ∀ t i j,
        localUpdate (networkAt M β W) (u β W t) t i j =
          -weightDerivative (fun V => lagrangian (networkAt M β V) t (u β V t)) W i j) ∧
      (∀ β, 0 ≤ β → ∀ η : ℝ, 0 ≤ η → ∀ w : ℝ → Weights n m,
        (∀ t, w t ∈ Ω) →
        ((∀ t i j, HasDerivAt (fun s => w s i j)
          (η * localUpdate (networkAt M β (w t)) (u β (w t) t) t i j) t) ↔
        (∀ t i j, HasDerivAt (fun s => w s i j)
          (-η * weightDerivative
            (fun V => lagrangian (networkAt M β V) t (u β V t)) (w t) i j) t))) ∧
      (∀ W ∈ Ω, ∀ t,
        (∀ i, i ∉ M.outputs → gradient (networkAt M 0 W) (uClamped W) t i = 0) ∧
        (∀ i, i ∈ M.outputs → ∀ dW : Weights n m,
          (fderiv ℝ (fun V => uClamped V t) W dW) i = 0)) ∧
      (∀ W ∈ Ω, ∀ t i j,
        Tendsto (fun β => localUpdate (networkAt M β W) (u β W t) t i j) atTop
          (𝓝 (-weightDerivative
            (fun V => lagrangian (networkAt M 0 V) t (uClamped V t)) W i j))) ∧
      (∀ W ∈ Ω, ∀ t i j,
        Tendsto (fun β => β⁻¹ * localUpdate (networkAt M β W) (u β W t) t i j)
          (𝓝[>] (0 : ℝ))
          (𝓝 (-weightDerivative (fun V => outputCost M t (u 0 V t)) W i j))))

end WantedExt.Biology.RealTimeDendriticErrorPropagationWanted
