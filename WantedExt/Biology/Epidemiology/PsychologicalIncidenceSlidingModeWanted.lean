/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# SEIR model with psychological incidence and sliding-mode control of exposure

The state is `x = (S, E, I)`, the fractions of susceptible, exposed and infectious individuals;
the removed fraction `R = 1 - (S + E + I)` is dropped, as in the source's reduction of (2) to (4).
The incidence `β₀ S I / (1 + α I²)` is non-monotone in `I`, with intervention strength `α ≥ 0`;
`μ` is the common birth and death rate, `σ` the rate of leaving latency and `γ` the recovery rate.
`Params.Admissible` records the source's positive parameters together with `α ≥ 0`, which keeps
`1 + α I² > 0`.

`feasible` is the region `Γ` of (6), `diseaseFree` the equilibrium `(1, 0, 0)`, `R0` the basic
reproduction number (10), which does not involve `α`, `jacobianDiseaseFree` the Jacobian (7) at
`(1, 0, 0)`, and `endemicInfected` the root (14) of `α I² + (β₀/μ) I - (R₀ - 1) = 0` for `α > 0`.

Local stability is stated as Lyapunov stability together with attraction from a neighbourhood of
the disease-free equilibrium, for forward integral curves that start in the feasible region;
instability is stated as the escape of feasible finite segments starting arbitrarily close. No
linearization statement, and no solution existence, is asserted, and nothing is stated at
`R₀ = 1`. The endemic clauses quantify over feasible equilibria with a positive infectious
fraction, which is what "endemic equilibrium" means here.

The sliding-mode clauses follow Section 4: the sliding variable is `ς = Λ (E - E_d)` (18), the
constant-rate reaching law is `ς' = -κ sign ς` (19), and the control law (23) is stated as the
value of `α` realizing that law, under the positivity the divisions need. The Lyapunov clause
takes `Λ = 1`, as the source does, with a disturbance `ε` in the `E` equation bounded by `φ`; its
finite-time bound `|ς 0| / (κ - φ)` is the explicit form of the finite-time reaching that the
source states without a bound. The controlled dynamics and the reaching law are imposed where
`E ≠ E_d`, off the sliding surface: the switching right-hand side has no classical derivative at
the instant the surface is reached, so imposing them there would make the clause vacuous.

Sources: G. Rohith, K. B. Devika, "Dynamics and control of COVID-19 pandemic with nonlinear
incidence rates", Nonlinear Dynamics 101 (2020) 2013-2026, Section 2 (model (4), feasible region
(6), Jacobian (7), characteristic equation (8) and (11), `R₀` (10), Theorems 1 and 2 with
equations (12)-(14)) and Section 4 (sliding surface (18), reaching law (19), control law (23) and
the Lyapunov analysis (24)-(33)), https://doi.org/10.1007/s11071-020-05774-5.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

namespace WantedExt.Biology.Epidemiology.PsychologicalIncidenceSlidingModeWanted

open Filter Topology

/-- **Parameters of the SEIR model with psychological incidence**, with no sign assumptions:
birth and death rate `μ`, latency exit rate `σ`, recovery rate `γ`, contact rate `β₀` and
intervention strength `α`. -/
structure Params where
  /-- Birth and death rate `μ`. -/
  μ : ℝ
  /-- Rate `σ` at which exposed individuals become infectious; `1 / σ` is the mean latent
  period. -/
  σ : ℝ
  /-- Recovery rate `γ`. -/
  γ : ℝ
  /-- Contact rate `β₀`. -/
  β₀ : ℝ
  /-- Strength `α` of the behavioural response in the incidence `β₀ S I / (1 + α I²)`. -/
  α : ℝ

namespace Params

/-- The source's parameter restrictions: positive birth and death, latency exit, recovery and
contact rates, and a nonnegative intervention strength, so that `1 + α I² > 0`. -/
structure Admissible (P : Params) : Prop where
  /-- The birth and death rate is positive. -/
  birth_pos : 0 < P.μ
  /-- The latency exit rate is positive. -/
  latency_pos : 0 < P.σ
  /-- The recovery rate is positive. -/
  recovery_pos : 0 < P.γ
  /-- The contact rate is positive. -/
  contact_pos : 0 < P.β₀
  /-- The intervention strength is nonnegative. -/
  intervention_nonneg : 0 ≤ P.α

/-- The psychological (non-monotone) incidence `β₀ S I / (1 + α I²)` of the source's (1). -/
noncomputable def incidence (P : Params) (S I : ℝ) : ℝ := P.β₀ * S * I / (1 + P.α * I ^ 2)

/-- **Vector field of the model.** For the state `x = (S, E, I)` (`x 0 = S`, `x 1 = E`,
`x 2 = I`), the right-hand side of the source's (4),

`S' = μ - β₀ S I / (1 + α I²) - μ S`, `E' = β₀ S I / (1 + α I²) - (σ + μ) E`,
`I' = σ E - (γ + μ) I`. -/
noncomputable def field (P : Params) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![P.μ - P.incidence (x 0) (x 2) - P.μ * x 0,
    P.incidence (x 0) (x 2) - (P.σ + P.μ) * x 1,
    P.σ * x 1 - (P.γ + P.μ) * x 2]

/-- **Basic reproduction number** `R₀ = σ β₀ / ((μ + σ)(μ + γ))`, the source's (10). It does not
involve `α`. -/
noncomputable def R0 (P : Params) : ℝ := P.σ * P.β₀ / ((P.μ + P.σ) * (P.μ + P.γ))

/-- The Jacobian (7) of the field at the disease-free equilibrium `(1, 0, 0)`:
`![-μ, 0, -β₀; 0, -(μ + σ), β₀; 0, σ, -(μ + γ)]`. -/
def jacobianDiseaseFree (P : Params) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-P.μ, 0, -P.β₀;
    0, -(P.μ + P.σ), P.β₀;
    0, P.σ, -(P.μ + P.γ)]

/-- The infectious fraction `I*` of the endemic equilibrium for `α > 0`: the positive root (14)
`(-β₀/μ + √(β₀²/μ² + 4 α (R₀ - 1))) / (2 α)` of `α I² + (β₀/μ) I - (R₀ - 1) = 0`. -/
noncomputable def endemicInfected (P : Params) : ℝ :=
  (-(P.β₀ / P.μ) + Real.sqrt ((P.β₀ / P.μ) ^ 2 + 4 * P.α * (P.R0 - 1))) / (2 * P.α)

end Params

open Params

/-- The feasible region `Γ` of the source's (6): nonnegative fractions with
`S + E + I ≤ 1`. -/
def feasible : Set (Fin 3 → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}

/-- The disease-free equilibrium `(1, 0, 0)`. -/
def diseaseFree : Fin 3 → ℝ := ![1, 0, 0]

/-- **SEIR model with psychological incidence and sliding-mode control of exposure.**
For admissible parameters:

* the feasible region is positively invariant along forward integral curves;
* the incidence is non-monotone in `I` for `α > 0`: strictly increasing below `α^{-1/2}` and
  strictly decreasing above it;
* the field has the Jacobian (7) at the disease-free equilibrium, whose characteristic polynomial
  is `(λ + μ) (λ² + (2μ + γ + σ) λ + (μ + σ)(μ + γ)(1 - R₀))`, the source's (11);
* Theorem 1: for `R₀ < 1` the disease-free equilibrium is Lyapunov stable and attracts the
  feasible curves that start near it, and for `R₀ > 1` feasible initial states arbitrarily close
  to it have feasible finite solution segments that leave a fixed neighbourhood;
* Theorem 2 with (12)-(14): for `R₀ > 1` exactly one feasible equilibrium has a positive
  infectious fraction, that fraction satisfies `α I² + (β₀/μ) I - (R₀ - 1) = 0` and equals
  `endemicInfected` when `α > 0`, with `E* = (γ + μ) I*/σ` and `S* = (1 + α I*²)/R₀`, and it
  decreases strictly as `α` increases; for `R₀ < 1` no feasible equilibrium has a positive
  infectious fraction;
* Section 4: the control law (23) realizes the constant-rate reaching law (19) for the sliding
  variable `ς = Λ (E - E_d)`, and, for `Λ = 1` and a disturbance bounded by `φ`, the Lyapunov
  function `V = ς²/2` obeys `V' ≤ -|ς| (κ - φ)` off the surface, so for `κ > φ` the surface
  `E = E_d` is reached by time `|ς 0| / (κ - φ)`.

Source: G. Rohith, K. B. Devika, Nonlinear Dynamics 101 (2020) 2013-2026, Sections 2 and 4,
https://doi.org/10.1007/s11071-020-05774-5. -/
theorem_wanted psychologicalIncidence_threshold_endemic_and_slidingMode
    (P : Params) (hP : P.Admissible) :
    (∀ x : ℝ → Fin 3 → ℝ, IsIntegralCurveOn x (fun _ => P.field) (Set.Ici 0) →
      x 0 ∈ feasible → ∀ t, 0 ≤ t → x t ∈ feasible) ∧
    (0 < P.α → ∀ S : ℝ, 0 < S →
      StrictMonoOn (fun I => P.incidence S I) (Set.Icc 0 (Real.sqrt P.α)⁻¹) ∧
      StrictAntiOn (fun I => P.incidence S I) (Set.Ici (Real.sqrt P.α)⁻¹)) ∧
    HasFDerivAt P.field
      (LinearMap.toContinuousLinearMap P.jacobianDiseaseFree.mulVecLin) diseaseFree ∧
    (∀ lam : ℝ, P.jacobianDiseaseFree.charpoly.eval lam =
      (lam + P.μ) * (lam ^ 2 + (2 * P.μ + P.γ + P.σ) * lam +
        (P.μ + P.σ) * (P.μ + P.γ) * (1 - P.R0))) ∧
    (P.R0 < 1 →
      (∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → Fin 3 → ℝ,
        IsIntegralCurveOn x (fun _ => P.field) (Set.Ici 0) → x 0 ∈ feasible →
          dist (x 0) diseaseFree < δ → ∀ t, 0 ≤ t → dist (x t) diseaseFree < ε) ∧
      ∃ δ > 0, ∀ x : ℝ → Fin 3 → ℝ, IsIntegralCurveOn x (fun _ => P.field) (Set.Ici 0) →
        x 0 ∈ feasible → dist (x 0) diseaseFree < δ → Tendsto x atTop (𝓝 diseaseFree)) ∧
    (1 < P.R0 →
      ∃ ε > 0, ∀ δ > 0, ∃ x₀ : Fin 3 → ℝ, x₀ ∈ feasible ∧ dist x₀ diseaseFree < δ ∧
        ∃ T : ℝ, 0 ≤ T ∧ ∃ x : ℝ → Fin 3 → ℝ, x 0 = x₀ ∧
          (∀ t ∈ Set.Icc 0 T, HasDerivAt x (P.field (x t)) t) ∧
          (∀ t ∈ Set.Icc 0 T, x t ∈ feasible) ∧ ε ≤ dist (x T) diseaseFree) ∧
    (1 < P.R0 → ∃! x : Fin 3 → ℝ, x ∈ feasible ∧ P.field x = 0 ∧ 0 < x 2) ∧
    (1 < P.R0 → ∀ x : Fin 3 → ℝ, x ∈ feasible → P.field x = 0 → 0 < x 2 →
      P.α * x 2 ^ 2 + P.β₀ / P.μ * x 2 - (P.R0 - 1) = 0 ∧
      x 1 = (P.γ + P.μ) * x 2 / P.σ ∧ x 0 = (1 + P.α * x 2 ^ 2) / P.R0 ∧
      (0 < P.α → x 2 = P.endemicInfected)) ∧
    (P.R0 < 1 → ∀ x : Fin 3 → ℝ, x ∈ feasible → P.field x = 0 → x 2 = 0) ∧
    (1 < P.R0 → ∀ a b : ℝ, 0 < a → a < b →
      { P with α := b }.endemicInfected < { P with α := a }.endemicInfected) ∧
    (∀ Λ κ Ed S E I a : ℝ, 0 < Λ → 0 < κ → 0 < S → 0 < I → 0 ≤ a →
      (P.σ + P.μ) * E - κ / Λ * Real.sign (Λ * (E - Ed)) ≠ 0 →
      (Λ * (P.β₀ * S * I / (1 + a * I ^ 2) - (P.σ + P.μ) * E) =
          -κ * Real.sign (Λ * (E - Ed)) ↔
        a = (P.β₀ * S * I / ((P.σ + P.μ) * E - κ / Λ * Real.sign (Λ * (E - Ed))) - 1)
          / I ^ 2)) ∧
    (∀ κ φ Ed : ℝ, 0 < κ → 0 ≤ φ → ∀ S E I a ε : ℝ → ℝ,
      (∀ t, 0 ≤ t → |ε t| ≤ φ) →
      (∀ t, 0 ≤ t → E t ≠ Ed → HasDerivAt E
        (P.β₀ * S t * I t / (1 + a t * I t ^ 2) - (P.σ + P.μ) * E t + ε t) t) →
      (∀ t, 0 ≤ t → E t ≠ Ed → P.β₀ * S t * I t / (1 + a t * I t ^ 2) - (P.σ + P.μ) * E t =
        -κ * Real.sign (E t - Ed)) →
      (∀ t, 0 ≤ t → E t ≠ Ed → ∃ v : ℝ, HasDerivAt (fun s => (E s - Ed) ^ 2 / 2) v t ∧
        v ≤ -|E t - Ed| * (κ - φ)) ∧
      (φ < κ → ∃ T : ℝ, 0 ≤ T ∧ T ≤ |E 0 - Ed| / (κ - φ) ∧ E T = Ed))

end WantedExt.Biology.Epidemiology.PsychologicalIncidenceSlidingModeWanted
