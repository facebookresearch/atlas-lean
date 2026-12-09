/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import WantedExt.Analysis.EulerLagrangeWanted
import all WantedExt.Analysis.EulerLagrangeWanted
public import Mathlib

@[expose] public section

namespace WantedExt.Biology.NeuronalLeastActionWanted

open MeasureTheory Filter Topology
open scoped ContDiff
open MathlibExt.Analysis.EulerLagrangeWanted.Analysis

/-- **Neuronal network.** A network with $n$ network neurons and $m$ input neurons consists of input
weights $W_{\mathrm{in}} \in \mathbb{R}^{n \times m}$, recurrent weights
$W_{\mathrm{net}} \in \mathbb{R}^{n \times n}$, a transfer function
$\rho : \mathbb{R} \to \mathbb{R}$, real parameters $\tau$ (time constant) and $\beta$ (nudging
strength), a set $O$ of output neurons among the network neurons, input voltages
$u_{\mathrm{in},j}(t)$ for the input neurons and target voltages $u^*_i(t)$ for the network neurons.
Network and input neurons are indexed separately. -/
structure Network (n m : ℕ) where
  inputWeights : Matrix (Fin n) (Fin m) ℝ
  recurrentWeights : Matrix (Fin n) (Fin n) ℝ
  transfer : ℝ → ℝ
  tau : ℝ
  beta : ℝ
  outputs : Finset (Fin n)
  inputVoltage : ℝ → Fin m → ℝ
  targetVoltage : ℝ → Fin n → ℝ

noncomputable def filteredDrive {n m : ℕ} (M : Network n m)
    (t : ℝ) (v : Fin n → ℝ) (i : Fin n) : ℝ :=
  (M.inputWeights.mulVec (fun j => M.transfer (M.inputVoltage t j))) i +
    (M.recurrentWeights.mulVec (fun j => M.transfer (v j))) i

noncomputable def mismatch {n m : ℕ} (M : Network n m)
    (t : ℝ) (v : Fin n → ℝ) (i : Fin n) : ℝ :=
  v i - filteredDrive M t v i

noncomputable def targetError {n m : ℕ} (M : Network n m)
    (t : ℝ) (v : Fin n → ℝ) (i : Fin n) : ℝ :=
  if i ∈ M.outputs then M.targetVoltage t i - v i else 0

noncomputable def lagrangian {n m : ℕ} (M : Network n m)
    (t : ℝ) (v : Fin n → ℝ) : ℝ :=
  (∑ i, (mismatch M t v i) ^ 2) / 2 +
    M.beta / 2 * ∑ i ∈ M.outputs, (M.targetVoltage t i - v i) ^ 2

noncomputable def futureFilter (tau : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ s in Set.Ici t, f s * Real.exp (-(s - t) / tau)) / tau

noncomputable def pastFilter (tau : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ s in Set.Iic t, f s * Real.exp (-(t - s) / tau)) / tau

noncomputable def prospective (tau : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  f t + tau * deriv f t

/-- **Past admissibility.** For $\tau \in \mathbb{R}$, a function $f : \mathbb{R} \to \mathbb{R}$ is
past-admissible if for every $t$ the functions $s \mapsto f(s)\,e^{-(t-s)/\tau}$ and
$s \mapsto f'(s)\,e^{-(t-s)/\tau}$ are integrable on $(-\infty, t]$, and $e^{t/\tau} f(t) \to 0$ as
$t \to -\infty$. By convention, $f'(s)$ is $0$ where the derivative does not exist. -/
def PastAdmissible (tau : ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ t, IntegrableOn (fun s => f s * Real.exp (-(t - s) / tau)) (Set.Iic t)) ∧
  (∀ t, IntegrableOn (fun s => deriv f s * Real.exp (-(t - s) / tau)) (Set.Iic t)) ∧
  Tendsto (fun t => Real.exp (t / tau) * f t) atBot (𝓝 0)

noncomputable def transformedLagrangian {n m : ℕ} (M : Network n m)
    (t : ℝ) (z v : Fin n → ℝ) : ℝ :=
  lagrangian M t (fun i => z i - M.tau * v i)

noncomputable def action {n m : ℕ} (M : Network n m)
    (z : ℝ → Fin n → ℝ) (a b : ℝ) : ℝ :=
  ∫ t in Set.Ioo a b,
    transformedLagrangian M t (z t) (fun i => deriv (fun s => z s i) t)

/-- **Coordinatewise stationary action.** A path $z : \mathbb{R} \to \mathbb{R}^n$ is stationary if,
for all real $a < b$, every network neuron $i$ and every infinitely differentiable $h$ of compact
support whose closed support lies in $(a, b)$, the function
$\varepsilon \mapsto \int_{(a,b)} L\big(t, z^\varepsilon(t) - \tau\,\dot z^\varepsilon(t)\big)\,dt$
has derivative $0$ at $\varepsilon = 0$ (the derivative exists). Here $z^\varepsilon$ is $z$ with
its $i$-th coordinate replaced by $z_i + \varepsilon h$, and
$L(t, v) = \tfrac12 \sum_k \big(v_k - (W_{\mathrm{in}}\,\rho(u_{\mathrm{in}}(t)))_k - (W_{\mathrm{net}}\,\rho(v))_k\big)^2 + \tfrac{\beta}{2} \sum_{o \in O} (u^*_o(t) - v_o)^2$,
with $\rho$ applied componentwise. By convention, a derivative that does not exist is $0$, and so is
the integral of a function that is not integrable. -/
def IsStationary {n m : ℕ} (M : Network n m) (z : ℝ → Fin n → ℝ) : Prop :=
  ∀ (a b : ℝ), a < b → ∀ (i : Fin n) (h : ℝ → ℝ),
    ContDiff ℝ ∞ h → HasCompactSupport h → tsupport h ⊆ Set.Ioo a b →
    HasDerivAt (fun ε : ℝ =>
      action M (fun t => Function.update (z t) i (z t i + ε * h t)) a b) 0 0

/-- **Coordinate Lagrangian.** For a voltage path $u : \mathbb{R} \to \mathbb{R}^n$ and a network
neuron $i$, the function $(t, y, v) \mapsto L(t, w)$. Here $w$ is $u(t)$ with its $i$-th coordinate
replaced by $y - \tau v$ (all other coordinates keep their values on the path), and $L$ is the
network Lagrangian
$L(t, w) = \tfrac12 \sum_k \big(w_k - (W_{\mathrm{in}}\,\rho(u_{\mathrm{in}}(t)))_k - (W_{\mathrm{net}}\,\rho(w))_k\big)^2 + \tfrac{\beta}{2} \sum_{o \in O} (u^*_o(t) - w_o)^2$.
-/
noncomputable def coordinateLagrangian {n m : ℕ} (M : Network n m)
    (u : ℝ → Fin n → ℝ) (i : Fin n) (t y v : ℝ) : ℝ :=
  lagrangian M t (Function.update (u t) i (y - M.tau * v))

noncomputable def gradient {n m : ℕ} (M : Network n m)
    (u : ℝ → Fin n → ℝ) (t : ℝ) (i : Fin n) : ℝ :=
  deriv (fun y => lagrangian M t (Function.update (u t) i y)) (u t i)

noncomputable def prospectiveDrive {n m : ℕ} (M : Network n m)
    (u : ℝ → Fin n → ℝ) (t : ℝ) (i : Fin n) : ℝ :=
  (M.inputWeights.mulVec
    (fun j => prospective M.tau (fun s => M.transfer (M.inputVoltage s j)) t)) i +
  (M.recurrentWeights.mulVec
    (fun j => prospective M.tau (fun s => M.transfer (u s j)) t)) i

/-- **Error residual.** For a voltage path $u$, a time $t$ and a network neuron $i$, the value
$\bar e_i - \rho'(u_i(t))\,(W_{\mathrm{net}}^{\mathsf T} \bar e)_i - \beta\,\bar e^*_i$. Here
$\bar e_k = u_k(t) - (W_{\mathrm{in}}\,\rho(u_{\mathrm{in}}(t)))_k - (W_{\mathrm{net}}\,\rho(u(t)))_k$;
$\bar e^*_i = u^*_i(t) - u_i(t)$ if $i \in O$ and $0$ otherwise; and $\rho'$ is the derivative of
the transfer function in its voltage argument (not a time derivative; $0$ where it does not exist).
-/
noncomputable def errorResidual {n m : ℕ} (M : Network n m)
    (u : ℝ → Fin n → ℝ) (t : ℝ) (i : Fin n) : ℝ :=
  mismatch M t (u t) i -
    deriv M.transfer (u t i) *
      (M.recurrentWeights.transpose.mulVec (mismatch M t (u t))) i -
    M.beta * targetError M t (u t) i

noncomputable def voltageResidual {n m : ℕ} (M : Network n m)
    (u : ℝ → Fin n → ℝ) (t : ℝ) (i : Fin n) : ℝ :=
  M.tau * deriv (fun s => u s i) t + u t i - prospectiveDrive M u t i -
    prospective M.tau (fun s => mismatch M s (u s) i) t

def ReducedDynamics {n m : ℕ} (M : Network n m)
    (u : ℝ → Fin n → ℝ) : Prop :=
  ∀ t i, voltageResidual M u t i = 0 ∧ errorResidual M u t i = 0

/-- **Euler–Lagrange dynamics of the neuronal least-action principle.** A finite network
with fixed input and recurrent weights, a positive time constant, and nonnegative nudging
has the mismatch-plus-output Lagrangian above. Discounted future voltages transform the action;
stationarity under coordinate variations gives the scalar Euler–Lagrange equation for each
neuron and the equivalent equation `g + tau * g' = 0` for the voltage gradient.

The trajectories, input, targets and transfer function are `C²`, and discounted future
integrals exist. These regularity assumptions justify the derivatives and finite-interval
first variations. The scalar specialization uses `IsVariationalExtremum`,
`lagrangianPartialX` and `lagrangianPartialV` from the Euler–Lagrange prerequisite,
and records its equation witness through `❰euler_lagrange_equation❱`.

For any finite reference time `t₀`, the integration constant is `g(t₀)` and the gradient,
which equals the error-recursion residual, decays exponentially. Initialization at negative
infinity is expressed by `exp(t / tau) * g(t) → 0` as `t → -∞`, the causal boundary condition
excluding the homogeneous solution; it gives zero gradient and the reduced network system.
`PastAdmissible` supplies the integrability and boundary conditions for filtering prospective
rates and errors. The voltage and moving-equilibrium identities hold exactly by the mismatch
definition; at finite initialization the error closure, hence the coupled reduced system,
has the stated transient. Asymptotic residual decay does not assert convergence of voltages.

Source: W. Senn et al., "A neuronal least-action principle for real-time learning in cortical
circuits", eLife 12 (2024), RP89674, Results, equations (1)–(7b), and Methods,
"Euler–Lagrange equations as inverse low-pass filters" and "Deriving the network dynamics",
https://doi.org/10.7554/eLife.89674. -/
public theorem_wanted neuronal_least_action_dynamics {n m : ℕ} (M : Network n m)
    (u z : ℝ → Fin n → ℝ)
    (hTau : 0 < M.tau) (hBeta : 0 ≤ M.beta)
    (hTransfer : ContDiff ℝ 2 M.transfer)
    (hInput : ∀ j, ContDiff ℝ 2 (fun t => M.inputVoltage t j))
    (hTarget : ∀ i, ContDiff ℝ 2 (fun t => M.targetVoltage t i))
    (hVoltage : ∀ i, ContDiff ℝ 2 (fun t => u t i))
    (hCoordinates : ∀ i, ContDiff ℝ 2 (fun t => z t i))
    (hFuture : ∀ t i,
      IntegrableOn (fun s => u s i * Real.exp (-(s - t) / M.tau)) (Set.Ici t))
    (hProspective : ∀ t i, z t i = futureFilter M.tau (fun s => u s i) t)
    (hStationary : IsStationary M z) :
    (∀ t i, u t i = z t i - M.tau * deriv (fun s => z s i) t) ∧
    (∀ (a b : ℝ) (hab : a < b) (i : Fin n),
      ∃ hL : ContDiff ℝ 2
        (fun p : ℝ × ℝ × ℝ => coordinateLagrangian M u i p.1 p.2.1 p.2.2),
      ∃ hExt : IsVariationalExtremum a b (coordinateLagrangian M u i) (fun t => z t i),
      ∃ hEquation : ∀ t ∈ Set.Ioo a b,
        lagrangianPartialX (coordinateLagrangian M u i) (fun s => z s i) t =
          deriv (lagrangianPartialV (coordinateLagrangian M u i) (fun s => z s i)) t,
      hEquation = ❰euler_lagrange_equation❱ (coordinateLagrangian M u i)
        (fun t => z t i) hab hL (hCoordinates i) hExt) ∧
    (∀ t i,
      lagrangianPartialX (coordinateLagrangian M u i) (fun s => z s i) t =
        gradient M u t i ∧
      lagrangianPartialV (coordinateLagrangian M u i) (fun s => z s i) t =
        -M.tau * gradient M u t i ∧
      (lagrangianPartialX (coordinateLagrangian M u i) (fun s => z s i) t -
          deriv (lagrangianPartialV (coordinateLagrangian M u i) (fun s => z s i)) t = 0 ↔
        gradient M u t i + M.tau * deriv (fun s => gradient M u s i) t = 0) ∧
      lagrangianPartialX (coordinateLagrangian M u i) (fun s => z s i) t =
        deriv (lagrangianPartialV (coordinateLagrangian M u i) (fun s => z s i)) t ∧
      gradient M u t i + M.tau * deriv (fun s => gradient M u s i) t = 0) ∧
    (∀ t i, errorResidual M u t i = gradient M u t i ∧
      voltageResidual M u t i = 0 ∧
      u t i = filteredDrive M t (u t) i + mismatch M t (u t) i) ∧
    (∀ (t₀ t : ℝ) (i : Fin n),
      gradient M u t i = gradient M u t₀ i * Real.exp (-(t - t₀) / M.tau) ∧
      errorResidual M u t i = gradient M u t₀ i * Real.exp (-(t - t₀) / M.tau)) ∧
    (∀ i, Tendsto (fun t => gradient M u t i) atTop (𝓝 0) ∧
      Tendsto (fun t => errorResidual M u t i) atTop (𝓝 0) ∧
      Tendsto (fun t => voltageResidual M u t i) atTop (𝓝 0)) ∧
    ((∀ i, Tendsto (fun t => Real.exp (t / M.tau) * gradient M u t i)
        atBot (𝓝 0)) →
      (∀ t i, gradient M u t i = 0) ∧ ReducedDynamics M u) ∧
    (((∀ i, PastAdmissible M.tau (fun t => u t i)) ∧
      (∀ i, PastAdmissible M.tau (fun t => M.transfer (u t i))) ∧
      (∀ j, PastAdmissible M.tau (fun t => M.transfer (M.inputVoltage t j))) ∧
      (∀ i, PastAdmissible M.tau (fun t => mismatch M t (u t) i))) →
      (∀ t i,
        pastFilter M.tau (prospective M.tau (fun s => M.transfer (u s i))) t =
          M.transfer (u t i) ∧
        pastFilter M.tau (prospective M.tau (fun s => mismatch M s (u s) i)) t =
          mismatch M t (u t) i ∧
        pastFilter M.tau (fun s => prospectiveDrive M u s i +
          prospective M.tau (fun r => mismatch M r (u r) i) s) t = u t i) ∧
      (∀ t j,
        pastFilter M.tau
          (prospective M.tau (fun s => M.transfer (M.inputVoltage s j))) t =
          M.transfer (M.inputVoltage t j)))

end WantedExt.Biology.NeuronalLeastActionWanted
