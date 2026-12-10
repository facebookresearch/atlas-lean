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

/-- **Weight matrix.**
A real matrix with one row per network neuron and one column per presynaptic neuron, the $m$ input
neurons and the $n$ network neurons indexed separately; it combines the input weights
$W_{\mathrm{in}}$ and the recurrent weights $W_{\mathrm{net}}$ column-wise. -/
abbrev Weights (n m : ℕ) := Matrix (Fin n) (Fin m ⊕ Fin n) ℝ

/-- **Network at given weights and nudging.**
For a network $M$, a nudging strength $\beta$ and a weight matrix $W$, the network whose input
weights are the input columns of $W$, whose recurrent weights are its network columns and whose
nudging strength is $\beta$; the transfer function, time constant, output neurons, input voltages
and target voltages are those of $M$. -/
def networkAt {n m : ℕ} (M : Network n m) (β : ℝ) (W : Weights n m) : Network n m :=
  { M with
    inputWeights := fun i j => W i (Sum.inl j)
    recurrentWeights := fun i j => W i (Sum.inr j)
    beta := β }

/-- **Presynaptic rates.**
For a network with transfer function $\rho$, network voltages $v$ and a time $t$, the vector of
low-pass filtered presynaptic rates $\bar r$: entry $\rho(u_{\mathrm{in},j}(t))$ for input neuron
$j$ and entry $\rho(v_j)$ for network neuron $j$. -/
def presynapticRate {n m : ℕ} (M : Network n m) (v : Fin n → ℝ)
    (t : ℝ) : Fin m ⊕ Fin n → ℝ :=
  Sum.elim (fun j => M.transfer (M.inputVoltage t j)) (fun j => M.transfer (v j))

/-- **Local plasticity update.**
For network voltages $v$ at time $t$, the matrix $\bar e\,\bar r^{\mathsf T}$ with entries
$\bar e_i\,\bar r_j$. Here $\bar e_i = v_i - (W_{\mathrm{in}}\,\rho(u_{\mathrm{in}}(t)))_i -
(W_{\mathrm{net}}\,\rho(v))_i$ is the somato-dendritic mismatch error of network neuron $i$, and
$\bar r_j$ is the presynaptic rate of input or network neuron $j$. The plasticity rule
$\dot W = \eta\,\bar e\,\bar r^{\mathsf T}$ is its multiple by the learning rate $\eta$. -/
noncomputable def localUpdate {n m : ℕ} (M : Network n m) (v : Fin n → ℝ)
    (t : ℝ) : Weights n m :=
  fun i j => mismatch M t v i * presynapticRate M v t j

/-- **Output cost.**
For target voltages $u^*$, output neurons $O$, network voltages $v$ and a time $t$, the cost
$C = \tfrac12 \sum_{o \in O} \big(u^*_o(t) - v_o\big)^2$. -/
noncomputable def outputCost {n m : ℕ} (M : Network n m) (t : ℝ)
    (v : Fin n → ℝ) : ℝ :=
  (∑ i ∈ M.outputs, (M.targetVoltage t i - v i) ^ 2) / 2

/-- **Partial derivative in one weight.**
For a real function $f$ of the weight matrix, a weight matrix $W$, a network neuron $i$ and an input
or network neuron $j$, the Fréchet derivative of $f$ at $W$ applied to the matrix with $1$ in entry
$(i, j)$ and $0$ elsewhere, that is $\partial f/\partial W_{ij}$; by convention it is $0$ when $f$
is not differentiable at $W$. Composing an objective with the voltage response before applying this
definition gives a total derivative. -/
noncomputable def weightDerivative {n m : ℕ} (f : Weights n m → ℝ)
    (W : Weights n m) (i : Fin n) (j : Fin m ⊕ Fin n) : ℝ :=
  fderiv ℝ f W (Matrix.single i j 1)

/-- **Filtered input.**
For $\tau \in \mathbb{R}$, a pair of measures $(\mu_1, \mu_2)$ on $\mathbb{R}$ (the input encoded as
the difference $\mu_1 - \mu_2$, so that it may contain Dirac masses) and
$r : \mathbb{R} \to \mathbb{R}$, the statement that $r$ is locally integrable, that for every $t$
the function $s \mapsto e^{-(t-s)/\tau}$ is integrable on $(-\infty, t]$ for $\mu_1$ and for
$\mu_2$, and that for every $t$, $r(t) = \frac{1}{\tau}\big(\int_{(-\infty, t]}
e^{-(t-s)/\tau}\,d\mu_1(s) - \int_{(-\infty, t]} e^{-(t-s)/\tau}\,d\mu_2(s)\big)$. The closed
interval fixes the right-continuous convention at atoms. -/
def IsFilteredInput (tau : ℝ) (μ : Measure ℝ × Measure ℝ) (r : ℝ → ℝ) : Prop :=
  LocallyIntegrable r ∧
  (∀ t, IntegrableOn (fun s => Real.exp (-(t - s) / tau)) (Set.Iic t) μ.1 ∧
    IntegrableOn (fun s => Real.exp (-(t - s) / tau)) (Set.Iic t) μ.2) ∧
  ∀ t, r t = ((∫ s in Set.Iic t, Real.exp (-(t - s) / tau) ∂μ.1) -
    (∫ s in Set.Iic t, Real.exp (-(t - s) / tau) ∂μ.2)) / tau

/-- **Weak voltage dynamics.**
For a network with input weights $W_{\mathrm{in}}$, recurrent weights $W_{\mathrm{net}}$ and time
constant $\tau$, input rates given as differences of measures $\mu_{j,1} - \mu_{j,2}$, functionals
$r_{\mathrm{net},j}$ and $e_i$ on test functions (independent of $u$), and a voltage path $u$: the
statement that for every network neuron $i$ and every infinitely differentiable, compactly supported
$\varphi$, $-\tau \int u_i\,\varphi'\,dt = -\int u_i\,\varphi\,dt + \sum_j
W_{\mathrm{in},ij}\big(\int \varphi\,d\mu_{j,1} - \int \varphi\,d\mu_{j,2}\big) + \sum_j
W_{\mathrm{net},ij}\,r_{\mathrm{net},j}(\varphi) + e_i(\varphi)$, the weak form of $\tau\dot u =
-u + W_{\mathrm{in}} r_{\mathrm{in}} + W_{\mathrm{net}} r_{\mathrm{net}} + e$. By convention the
integral of a non-integrable function is $0$. -/
def WeakVoltageDynamics {n m : ℕ} (M : Network n m) (μ : Fin m → Measure ℝ × Measure ℝ)
    (rNet e : Fin n → (ℝ → ℝ) → ℝ) (u : ℝ → Fin n → ℝ) : Prop :=
  ∀ (i : Fin n) (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
    -M.tau * (∫ t, u t i * deriv φ t) =
      -(∫ t, u t i * φ t) +
      (∑ j, M.inputWeights i j * ((∫ t, φ t ∂(μ j).1) - (∫ t, φ t ∂(μ j).2))) +
      (∑ j, M.recurrentWeights i j * rNet j φ) + e i φ

/-- **Real-time dendritic error propagation (rt-DeEP) as gradient descent.** A finite network
with a positive time constant `tau` may have arbitrary recurrent connectivity. On a nonempty open
weight domain, let `u β W t` be a chosen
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
Jacobian. This finite-time correction is not stated in the source; it combines the source's
Eq. (28) with the solution of its Euler–Lagrange equation. Initialization at negative infinity is
the causal boundary condition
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
