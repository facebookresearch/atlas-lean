/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Interval.Set.ProjIcc

/-!
# Optimal public-health incentive in the imitation-dynamics vaccination model

An outbreak of susceptible and infected fractions `S`, `I` is coupled with the imitation
(replicator) dynamics of the fraction `x` of vaccinators, and a public-health effort
`u(t) ∈ [0, uMax]` raises the payoff of vaccinating by `f (u t)`. The planner maximizes minus the
cost of new infections and of effort over a finite horizon. The main declaration,
`exists_optimal_control`, states that an optimal control exists and that every optimal pair
satisfies Pontryagin's maximum principle with zero terminal adjoints, with its stationarity and
projection consequences.

## References

* A. Deka, B. Pantha and S. Bhattacharyya, "Optimal Management of Public Perceptions During A Flu
  Outbreak: A Game-Theoretic Perspective", Bulletin of Mathematical Biology 82 (2020), 139.
* C. T. Bauch, "Imitation dynamics predict vaccinating behaviour", Proceedings of the Royal
  Society B 272 (2005), 1669–1675.
-/

@[expose] public section

namespace WantedExt.Biology.ImitationVaccinationControlWanted

open Set MeasureTheory

/-- Parameters of the controlled outbreak and imitation dynamics: the transmission rate $\beta$, the
recovery rate $\gamma$, the strategy-sampling rate $k$, the perceived vaccine morbidity risk $r_v$,
the infection morbidity risk $r_i$, the sensitivity $m$ to infection prevalence, the cost $c_I$ per
new infection, the cost $\eta$ per unit public-health effort, and the maximum effort
$u_{\max}$. -/
structure Params where
  /-- Transmission rate. -/
  beta : ℝ
  /-- Recovery rate. -/
  gamma : ℝ
  /-- Strategy-sampling rate. -/
  k : ℝ
  /-- Perceived vaccine morbidity risk. -/
  rv : ℝ
  /-- Infection morbidity risk. -/
  ri : ℝ
  /-- Sensitivity to infection prevalence. -/
  m : ℝ
  /-- Cost per new infection. -/
  cI : ℝ
  /-- Cost per unit public-health effort. -/
  eta : ℝ
  /-- Maximum public-health effort. -/
  uMax : ℝ

/-- Feasible fractions $(S, I, x)$: $0 \le S$, $0 \le I$, $S + I \le 1$ (removed individuals occupy
the rest) and $0 < x < 1$. -/
def Feasible (q : Fin 3 → ℝ) : Prop :=
  0 ≤ q 0 ∧ 0 ≤ q 1 ∧ q 0 + q 1 ≤ 1 ∧ q 2 ∈ Ioo 0 1

/-- For parameters with transmission rate $\beta$, recovery rate $\gamma$, strategy-sampling rate
$k$, perceived vaccine morbidity risk $r_v$, infection morbidity risk $r_i$ and sensitivity $m$ to
infection prevalence, an incentive $f \colon \mathbb R \to \mathbb R$, a state $q = (S, I, x)$ of
susceptible and infected fractions and vaccinator fraction, and an effort $u$: the right-hand side

$$F(q, u) = \bigl(-\beta S I - x S,\ \beta S I - \gamma I,
  \ k x (1 - x)(-r_v + r_i m I + f(u))\bigr)$$

of the controlled outbreak and imitation dynamics. -/
noncomputable def field (p : Params) (f : ℝ → ℝ) (q : Fin 3 → ℝ) (u : ℝ) : Fin 3 → ℝ :=
  ![-p.beta * q 0 * q 1 - q 2 * q 0,
    p.beta * q 0 * q 1 - p.gamma * q 1,
    p.k * q 2 * (1 - q 2) * (-p.rv + p.ri * p.m * q 1 + f u)]

/-- For parameters with maximum effort $u_{\max}$, an incentive $f$, a horizon $T$ and an initial
state $q_0$: an effort $u \colon \mathbb R \to \mathbb R$ and a path $q = (S, I, x)$ such that
$u$ is measurable with $u(t) \in [0, u_{\max}]$ for $t \in [0, T]$; $q$ is continuous on
$[0, T]$ with $S(t) \ge 0$, $I(t) \ge 0$, $S(t) + I(t) \le 1$ and $0 < x(t) < 1$ for
$t \in [0, T]$; and, writing $F$ for the right-hand side of the controlled outbreak and imitation
dynamics, $t \mapsto F(q(t), u(t))$ is integrable on $[0, T]$ and
$q(t) = q_0 + \int_0^t F(q(s), u(s))\,ds$ for $t \in [0, T]$. -/
def Trajectory (p : Params) (f : ℝ → ℝ) (T : ℝ) (q₀ : Fin 3 → ℝ)
    (u : ℝ → ℝ) (q : ℝ → Fin 3 → ℝ) : Prop :=
  Measurable u ∧ (∀ t ∈ Icc 0 T, u t ∈ Icc 0 p.uMax) ∧
    ContinuousOn q (Icc 0 T) ∧ (∀ t ∈ Icc 0 T, Feasible (q t)) ∧
    IntervalIntegrable (fun t => field p f (q t) (u t)) volume 0 T ∧
    ∀ t ∈ Icc 0 T, q t = q₀ + ∫ s in (0 : ℝ)..t, field p f (q s) (u s)

/-- For parameters with transmission rate $\beta$, cost $c_I$ per new infection and cost $\eta$ per
unit effort, a horizon $T$, an effort $u$ and a path $q = (S, I, x)$: the total reward
$\int_0^T \bigl(-c_I \beta S(t) I(t) - \eta u(t)\bigr)\,dt$, an oriented integral (the negative of
the integral over $[T, 0]$ when $T < 0$), taken to be $0$ when the integrand is not integrable. -/
noncomputable def objective (p : Params) (T : ℝ) (u : ℝ → ℝ)
    (q : ℝ → Fin 3 → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, -p.cI * p.beta * q t 0 * q t 1 - p.eta * u t

/-- For parameters, an incentive $f$, a horizon $T$ and an initial state $q_0$: an admissible effort
and path $(u, q)$ (a measurable effort with values in $[0, u_{\max}]$ on $[0, T]$ and a continuous
path with feasible fractions on $[0, T]$ whose right-hand side is integrable on $[0, T]$ and that
solves the integral equation of the controlled dynamics from $q_0$) whose total reward
$\int_0^T (-c_I \beta S I - \eta u)\,dt$ is at least that of every admissible effort and path with
the same parameters, $f$, $T$ and $q_0$. -/
def Optimal (p : Params) (f : ℝ → ℝ) (T : ℝ) (q₀ : Fin 3 → ℝ)
    (u : ℝ → ℝ) (q : ℝ → Fin 3 → ℝ) : Prop :=
  Trajectory p f T q₀ u q ∧ ∀ v z, Trajectory p f T q₀ v z →
    objective p T v z ≤ objective p T u q

/-- For parameters with transmission rate $\beta$, cost $c_I$ per new infection and cost $\eta$ per
unit effort, an incentive $f$, a state $q = (S, I, x)$, multipliers
$\ell = (\ell_1, \ell_2, \ell_3)$ and an effort $u$: the normal Pontryagin Hamiltonian

$$H(q, \ell, u) = -c_I \beta S I - \eta u
  + \ell_1 F_1(q, u) + \ell_2 F_2(q, u) + \ell_3 F_3(q, u),$$

where $F = (F_1, F_2, F_3)$ is the right-hand side
$\bigl(-\beta S I - x S,\ \beta S I - \gamma I,\ k x (1 - x)(-r_v + r_i m I + f(u))\bigr)$ of the
controlled outbreak and imitation dynamics. -/
noncomputable def hamiltonian (p : Params) (f : ℝ → ℝ) (q ℓ : Fin 3 → ℝ) (u : ℝ) : ℝ :=
  -p.cI * p.beta * q 0 * q 1 - p.eta * u + ∑ j, ℓ j * field p f q u j

/-- The state-coordinate partial derivatives of the Hamiltonian. -/
noncomputable def stateGradient (p : Params) (f : ℝ → ℝ) (q ℓ : Fin 3 → ℝ)
    (u : ℝ) (j : Fin 3) : ℝ :=
  deriv (fun a => hamiltonian p f (Function.update q j a) ℓ u) (q j)

/-- For parameters, an incentive $f$, a horizon $T$, an effort $u$ and a path $q$: multipliers
$\ell = (\ell_1, \ell_2, \ell_3)$, continuous on $[0, T]$, with $\ell(T) = 0$. Write $\partial_j H$
for the derivative of the Hamiltonian $H(q, \ell, u)$ in the $j$-th state coordinate, taken to be
$0$ where that derivative does not exist. Then each $t \mapsto \partial_j H(q(t), \ell(t), u(t))$ is
integrable on $[0, T]$; $\ell_j(t) = \int_t^T \partial_j H(q(s), \ell(s), u(s))\,ds$ for
$t \in [0, T]$; and $\ell_j'(t) = -\partial_j H(q(t), \ell(t), u(t))$ for almost every
$t \in (0, T)$. -/
def Adjoint (p : Params) (f : ℝ → ℝ) (T : ℝ) (u : ℝ → ℝ)
    (q ℓ : ℝ → Fin 3 → ℝ) : Prop :=
  ContinuousOn ℓ (Icc 0 T) ∧ ℓ T = 0 ∧
    (∀ j, IntervalIntegrable (fun t => stateGradient p f (q t) (ℓ t) (u t) j) volume 0 T) ∧
    (∀ t ∈ Icc 0 T, ∀ j,
      ℓ t j = ∫ s in t..T, stateGradient p f (q s) (ℓ s) (u s) j) ∧
    ∀ᵐ t ∂volume, t ∈ Ioo 0 T → ∀ j,
      HasDerivAt (fun s => ℓ s j) (-stateGradient p f (q t) (ℓ t) (u t) j) t

/-- **Optimal public-health incentive for vaccination imitation dynamics.** For $T > 0$,
$\beta, \gamma, r_v, r_i, m, c_I \ge 0$, $k, \eta, u_{\max} > 0$, a feasible initial state
$q_0 = (S_0, I_0, x_0)$ ($S_0, I_0 \ge 0$, $S_0 + I_0 \le 1$, $0 < x_0 < 1$) and an incentive
$f$ that is nondecreasing, continuous and concave on $[0, u_{\max}]$ with $f(0) = 0$, an
optimal measurable control exists. Every optimal pair has normal
adjoints, zero terminal adjoints (free terminal state, no terminal reward), and maximizes its
Hamiltonian almost everywhere. At a differentiable interior effort, the stationarity equation is
`-η + ℓₓ k x (1-x) f'(u) = 0`; its quotient form requires a nonzero multiplier.

The projection formula applies to a differentiable stationary candidate whenever the Hamiltonian is
strictly concave on the interval containing that candidate and the admissible efforts. This makes
explicit the domain needed when the candidate is outside the control bounds. Differentiability is
required only for stationarity, so incentives such as the square root at zero are included.
Trajectories and adjoints use integral equations, allowing discontinuous measurable controls. The
finite horizon, rate signs, feasible initial data and terminal conditions make explicit the standard
outbreak and free-terminal-state optimal-control assumptions.

The source does not prove the zero terminal adjoints (its Theorem 1 prints `λ(T) = 1`), the
projection onto `[0, uMax]` (it gives `u* = min(u_k*, uMax)`), or existence for a nonlinear
incentive (its proof argues from the convexity of the integrand in `u`).

Sources: A. Deka, B. Pantha and S. Bhattacharyya, "Optimal Management of Public Perceptions During A
Flu Outbreak: A Game-Theoretic Perspective", Bulletin of Mathematical Biology 82 (2020), 139, Eqs.
(2)–(12), Theorem 1 and Remark 1, https://doi.org/10.1007/s11538-020-00817-9; C. T. Bauch,
"Imitation dynamics predict vaccinating behaviour", Proceedings of the Royal Society B 272 (2005),
1669–1675, https://doi.org/10.1098/rspb.2005.3153. -/
theorem_wanted exists_optimal_control (p : Params) (f : ℝ → ℝ) (T : ℝ)
    (q₀ : Fin 3 → ℝ) (hT : 0 < T)
    (hRates : 0 ≤ p.beta ∧ 0 ≤ p.gamma ∧ 0 < p.k ∧ 0 ≤ p.rv ∧ 0 ≤ p.ri ∧ 0 ≤ p.m)
    (hCosts : 0 ≤ p.cI ∧ 0 < p.eta) (hBound : 0 < p.uMax) (hInitial : Feasible q₀)
    (hIncreasing : MonotoneOn f (Icc 0 p.uMax)) (hZero : f 0 = 0)
    (hContinuous : ContinuousOn f (Icc 0 p.uMax))
    (hConcave : ConcaveOn ℝ (Icc 0 p.uMax) f) :
    (∃ u q, Optimal p f T q₀ u q) ∧
      ∀ u q, Optimal p f T q₀ u q → ∃ ℓ, Adjoint p f T u q ℓ ∧
        ∀ᵐ t ∂volume, t ∈ Ioo 0 T →
          let H := hamiltonian p f (q t) (ℓ t)
          let A := ℓ t 2 * p.k * q t 2 * (1 - q t 2)
          (∀ a ∈ Icc 0 p.uMax, H a ≤ H (u t)) ∧
          (∀ d, u t ∈ Ioo 0 p.uMax → HasDerivAt f d (u t) →
            -p.eta + A * d = 0 ∧ (A ≠ 0 → d = p.eta / A)) ∧
          (∀ v, StrictConcaveOn ℝ (Icc (min 0 v) (max p.uMax v)) H →
            HasDerivAt H 0 v → u t = (projIcc 0 p.uMax (le_of_lt hBound) v : ℝ))

end WantedExt.Biology.ImitationVaccinationControlWanted
