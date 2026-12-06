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

/-- Parameters of the controlled outbreak and imitation dynamics. -/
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

/-- Feasible fractions `(S, I, x)`; removed individuals occupy the remaining population. -/
def Feasible (q : Fin 3 → ℝ) : Prop :=
  0 ≤ q 0 ∧ 0 ≤ q 1 ∧ q 0 + q 1 ≤ 1 ∧ q 2 ∈ Ioo 0 1

/-- Controlled SIR outbreak with two-strategy vaccination imitation dynamics. -/
noncomputable def field (p : Params) (f : ℝ → ℝ) (q : Fin 3 → ℝ) (u : ℝ) : Fin 3 → ℝ :=
  ![-p.beta * q 0 * q 1 - q 2 * q 0,
    p.beta * q 0 * q 1 - p.gamma * q 1,
    p.k * q 2 * (1 - q 2) * (-p.rv + p.ri * p.m * q 1 + f u)]

/-- Measurable bounded effort and its Carathéodory trajectory with the prescribed initial state. -/
def Trajectory (p : Params) (f : ℝ → ℝ) (T : ℝ) (q₀ : Fin 3 → ℝ)
    (u : ℝ → ℝ) (q : ℝ → Fin 3 → ℝ) : Prop :=
  Measurable u ∧ (∀ t ∈ Icc 0 T, u t ∈ Icc 0 p.uMax) ∧
    ContinuousOn q (Icc 0 T) ∧ (∀ t ∈ Icc 0 T, Feasible (q t)) ∧
    IntervalIntegrable (fun t => field p f (q t) (u t)) volume 0 T ∧
    ∀ t ∈ Icc 0 T, q t = q₀ + ∫ s in (0 : ℝ)..t, field p f (q s) (u s)

/-- Total running reward: negative new-infection costs and negative linear effort costs. -/
noncomputable def objective (p : Params) (T : ℝ) (u : ℝ → ℝ)
    (q : ℝ → Fin 3 → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, -p.cI * p.beta * q t 0 * q t 1 - p.eta * u t

/-- A feasible control and trajectory attaining the largest reward among all feasible pairs. -/
def Optimal (p : Params) (f : ℝ → ℝ) (T : ℝ) (q₀ : Fin 3 → ℝ)
    (u : ℝ → ℝ) (q : ℝ → Fin 3 → ℝ) : Prop :=
  Trajectory p f T q₀ u q ∧ ∀ v z, Trajectory p f T q₀ v z →
    objective p T v z ≤ objective p T u q

/-- The normal Pontryagin Hamiltonian for the linear-effort-cost objective. -/
noncomputable def hamiltonian (p : Params) (f : ℝ → ℝ) (q ℓ : Fin 3 → ℝ) (u : ℝ) : ℝ :=
  -p.cI * p.beta * q 0 * q 1 - p.eta * u + ∑ j, ℓ j * field p f q u j

/-- The state-coordinate partial derivatives of the Hamiltonian. -/
noncomputable def stateGradient (p : Params) (f : ℝ → ℝ) (q ℓ : Fin 3 → ℝ)
    (u : ℝ) (j : Fin 3) : ℝ :=
  deriv (fun a => hamiltonian p f (Function.update q j a) ℓ u) (q j)

/-- Adjoint equations with zero terminal values, in integral and almost-everywhere
derivative form. -/
def Adjoint (p : Params) (f : ℝ → ℝ) (T : ℝ) (u : ℝ → ℝ)
    (q ℓ : ℝ → Fin 3 → ℝ) : Prop :=
  ContinuousOn ℓ (Icc 0 T) ∧ ℓ T = 0 ∧
    (∀ j, IntervalIntegrable (fun t => stateGradient p f (q t) (ℓ t) (u t) j) volume 0 T) ∧
    (∀ t ∈ Icc 0 T, ∀ j,
      ℓ t j = ∫ s in t..T, stateGradient p f (q s) (ℓ s) (u s) j) ∧
    ∀ᵐ t ∂volume, t ∈ Ioo 0 T → ∀ j,
      HasDerivAt (fun s => ℓ s j) (-stateGradient p f (q t) (ℓ t) (u t) j) t

/-- **Optimal public-health incentive for vaccination imitation dynamics.** For a finite positive
horizon, nonnegative epidemiological rates and infection costs, positive sampling rate, effort
cost and effort bound, and feasible initial fractions with `0 < x₀ < 1`, an increasing continuous
concave incentive vanishing at zero admits an optimal measurable control. Every optimal pair has
normal adjoints, zero terminal adjoints (free terminal state, no terminal reward), and maximizes
its Hamiltonian almost everywhere. At a differentiable interior effort, the stationarity equation
is `-η + ℓₓ k x (1-x) f'(u) = 0`; its quotient form requires a nonzero multiplier.

The projection formula applies to a differentiable stationary candidate whenever the Hamiltonian
is strictly concave on the interval containing that candidate and the admissible efforts. This
makes explicit the domain needed when the candidate is outside the control bounds. Differentiability
is required only for stationarity, so incentives such as the square root at zero are included.
Trajectories and adjoints use integral equations, allowing discontinuous measurable controls.
The finite horizon, rate signs, feasible initial data and terminal conditions make explicit the
standard outbreak and free-terminal-state optimal-control assumptions.

For linear incentive the switching coefficient is `ξ ℓₓ k x (1-x) - η`: strict positive and negative
signs select the upper and lower bounds, respectively, while a zero coefficient permits every
admissible effort. The quadratic-incentive stationary candidate is not asserted to maximize a
concave Hamiltonian. The linear-incentive, quadratic-effort-cost projection example uses a different
objective from the linear-cost problem stated here; it is the variant of Theorem 2 of the source,
which is not stated here.

Theorem 1 of the source as printed gives the terminal condition `λ(T) = 1`, gives
`u* = min(u_k*, uMax)`, and proves existence from the convexity of the integrand in `u`. Here the
free terminal state with no terminal reward gives zero terminal adjoints, the bound `0 ≤ u` gives
the projection onto `[0, uMax]`, and existence for a nonlinear incentive uses the concavity and
monotonicity of `f`.

Sources: A. Deka, B. Pantha and S. Bhattacharyya, "Optimal Management of Public Perceptions During
A Flu Outbreak: A Game-Theoretic Perspective", Bulletin of Mathematical Biology 82 (2020), 139,
Eqs. (2)–(12), Theorem 1 and Remark 1, https://doi.org/10.1007/s11538-020-00817-9;
C. T. Bauch, "Imitation dynamics predict vaccinating behaviour", Proceedings of the Royal Society B
272 (2005), 1669–1675, https://doi.org/10.1098/rspb.2005.3153. -/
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
