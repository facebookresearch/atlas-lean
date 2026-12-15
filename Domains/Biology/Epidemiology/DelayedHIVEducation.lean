/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Topology.Order.IntermediateValue
import MathlibExt.Analysis.ODE.ScalarDelayCharacteristic

/-!
# Threshold dynamics of a delayed HIV/AIDS model with education campaigns

Denu, Ngoma and Salako (2021) model a population with recruitment `B` split into general
susceptibles `S₀`, susceptibles `S₁` practicing abstinence or faithfulness, susceptibles `S₂`
using condoms, infected individuals `I` and a removed class, with campaign information `Z` that
grows with the number of infections. With a delay `u ≥ 0` before newly infected individuals become
infectious, the subsystem without the removed class (system (1.2)) reads

  `S₀' = B - γ S₀ Z - β₀ S₀ I(t - u) - μ S₀`,
  `Sⱼ' = γⱼ S₀ Z - βⱼ Sⱼ I(t - u) - μ Sⱼ` (`j = 1, 2`),
  `Z' = q I - η Z`,  `I' = (β₀ S₀ + β₁ S₁ + β₂ S₂) I(t - u) - (μ + d) I`,

with `γ = γ₀ + γ₁ + γ₂`. The basic reproduction number is `R₀ = B β₀ / (μ (μ + d))` and the
critical death rate is `𝒟₀ = (μ + d) / (B / μ)`, so that `R₀ > 1` exactly when `β₀ > 𝒟₀`.
A state is linearly stable when every root of its characteristic function `det (ζ 𝟙 - 𝓜_u(ζ))`
lies in the open left half-plane.

## Main definitions

* `Params`, `Params.Admissible`: the parameters and their standing assumptions (all rates
  positive, `u ≥ 0`).
* `Params.IsSolution`, `Params.IsEquilibrium`, `Params.InPhaseSet`: solutions with a continuous
  infected history, equilibria, and the phase set `𝒳_u`.
* `Params.γ`, `Params.b₀`, `Params.R₀`, `Params.D₀`, `Params.G` and the equilibrium formulas
  `Params.eqS₀`, `Params.eqS₁`, `Params.eqS₂`, `Params.eqZ`.
* `Params.charMatrix`, `Params.charFun`, `Params.IsLinearlyStable`: the characteristic matrix
  and function of the linearization at a state, and linear stability.

## Main results

All results assume admissible parameters.

* `one_lt_R₀_iff`: `R₀ > 1` if and only if `β₀ > 𝒟₀`.
* `isSolution_const_iff`, `isEquilibrium_iff`, `isEquilibrium_zero_iff`: constant solutions are
  equilibria; an equilibrium with `I ≥ 0` is determined by its infected level `I` through (1.6),
  with `I = 0` (the disease-free equilibrium `E⁰ = (B / μ, 0, 0, 0, 0)`) or `G(I) = μ + d`.
* `existsUnique_G_eq`, `existsUnique_endemicEquilibrium` (Theorem 1.2): if `β₀ > 𝒟₀`, the
  equation `G(I) = μ + d` has exactly one root `I* > 0`, and the endemic equilibrium is unique.
* `charFun_diseaseFree`, `isLinearlyStable_diseaseFree_iff` (Theorem 1.1, Lemma 3.1): for every
  delay, `E⁰` is linearly stable if and only if `β₀ < 𝒟₀`.
* `IsSolution.inPhaseSet`: for a solution that is nonnegative for `t ≥ 0` and starts in `𝒳_u`,
  the state stays in `𝒳_u`.
* `IsSolution.eventually_I_le` (Lemma 3.2): for such a solution and `β ≥ β₀, β₁, β₂` with `β > 0`,
  `limsup I ≤ max (B / μ - (μ + d) / β) 0`.
* `IsSolution.tendsto_diseaseFree` (Theorem 1.1): if `β₀, β₁, β₂ ≤ 𝒟₀`, such a solution converges
  to `E⁰`.
* `IsSolution.eventually_I_le_of_D₀_lt` (Theorem 1.6, upper bound): if `β₁, β₂ ≤ β₀` and
  `β₀ > 𝒟₀`, such a solution has `limsup I ≤ (μ + d) (β₀ - 𝒟₀) / (𝒟₀ β₀)`; by
  `permanenceBound_le` this bound increases with `β₀`.

Nonnegativity of solutions is proved in
`Domains.Biology.Epidemiology.DelayedHIVEducationNonnegOfInPhaseSet`. The permanence of the
infection (Theorem 1.6, lower bounds) and the linear stability of the endemic equilibrium without
delay (Theorem 1.5) are stated in `WantedExt.Biology.Epidemiology.DelayedHIVEducationWanted`.

## References

* D. Denu, S. Ngoma and R. B. Salako, "Analysis of a time-delayed HIV/AIDS epidemic model with
  education campaigns", arXiv:2101.05925v2 (2021); published in Computational and Applied
  Mathematics 40(6) (2021), article 210, doi:10.1007/s40314-021-01601-8. Statement and equation
  numbers here are those of the arXiv version.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Domains.Biology.Epidemiology.DelayedHIVEducation

/-- **Delayed HIV/AIDS model with education campaigns: parameters.** The recruitment rate `B`
into the general susceptible class `S₀`, the natural death rate `μ`, the disease-induced death
rate `d`, the rate `q` at which campaign information grows per infective and its decay rate `η`,
the response rates `γ₀`, `γ₁`, `γ₂` at which `S₀` moves to the removed class `R`, to the class
`S₁` (abstinence or faithfulness) and to the class `S₂` (condom use), the transmission rates
`β₀`, `β₁`, `β₂` of `S₀`, `S₁`, `S₂`, and the delay `u` before a newly infected individual
becomes infectious.

Source: D. Denu, S. Ngoma and R. B. Salako, "Analysis of a time-delayed HIV/AIDS epidemic model with
education campaigns", arXiv:2101.05925v2 (2021), Section 1.1, system (1.1) and Table 1. -/
structure Params where
  /-- Recruitment rate into `S₀`. -/
  B : ℝ
  /-- Natural death rate. -/
  μ : ℝ
  /-- Disease-induced death rate. -/
  d : ℝ
  /-- Growth rate of campaign information per infective. -/
  q : ℝ
  /-- Decay rate of campaign information. -/
  η : ℝ
  /-- Rate of moving from `S₀` to the removed class `R`. -/
  γ₀ : ℝ
  /-- Rate of moving from `S₀` to `S₁`. -/
  γ₁ : ℝ
  /-- Rate of moving from `S₀` to `S₂`. -/
  γ₂ : ℝ
  /-- Transmission rate of `S₀`. -/
  β₀ : ℝ
  /-- Transmission rate of `S₁`. -/
  β₁ : ℝ
  /-- Transmission rate of `S₂`. -/
  β₂ : ℝ
  /-- Delay before a newly infected individual becomes infectious. -/
  u : ℝ

namespace Params

variable (p : Params)

/-- **Delayed HIV/AIDS model: standing assumptions.** All rates are positive:
`B, μ, d, q, η, γ₀, γ₁, γ₂, β₀, β₁, β₂ > 0`, and the delay is nonnegative, `u ≥ 0`.

Source: D. Denu, S. Ngoma and R. B. Salako, "Analysis of a time-delayed HIV/AIDS epidemic model with
education campaigns", arXiv:2101.05925v2 (2021), Section 1.2, the hypotheses on system (1.2). -/
structure Admissible : Prop where
  B_pos : 0 < p.B
  μ_pos : 0 < p.μ
  d_pos : 0 < p.d
  q_pos : 0 < p.q
  η_pos : 0 < p.η
  γ₀_pos : 0 < p.γ₀
  γ₁_pos : 0 < p.γ₁
  γ₂_pos : 0 < p.γ₂
  β₀_pos : 0 < p.β₀
  β₁_pos : 0 < p.β₁
  β₂_pos : 0 < p.β₂
  u_nonneg : 0 ≤ p.u

/-- **Delayed HIV/AIDS model: total response rate.** `γ = γ₀ + γ₁ + γ₂`, the rate at which
campaign information moves individuals out of `S₀`, per unit of information.

Source: D. Denu, S. Ngoma and R. B. Salako, "Analysis of a time-delayed HIV/AIDS epidemic model with
education campaigns", arXiv:2101.05925v2 (2021), Section 1.2, after (1.6). -/
def γ : ℝ := p.γ₀ + p.γ₁ + p.γ₂

/-- **Delayed HIV/AIDS model: removal coefficient of `S₀` at an equilibrium.**
`b₀ = β₀ + (q / η) γ` with `γ = γ₀ + γ₁ + γ₂` (`Params.γ`).

Source: D. Denu, S. Ngoma and R. B. Salako, "Analysis of a time-delayed HIV/AIDS epidemic model with
education campaigns", arXiv:2101.05925v2 (2021), Section 1.2, after (1.6). -/
noncomputable def b₀ : ℝ := p.β₀ + p.q / p.η * p.γ

/-- **Delayed HIV/AIDS model: basic reproduction number.** `R₀ = B β₀ / (μ (μ + d))`.

Source: D. Denu, S. Ngoma and R. B. Salako, "Analysis of a time-delayed HIV/AIDS epidemic model with
education campaigns", arXiv:2101.05925v2 (2021), Section 1.2, equation (1.7). -/
noncomputable def R₀ : ℝ := p.B * p.β₀ / (p.μ * (p.μ + p.d))

/-- **Delayed HIV/AIDS model: critical death rate.** `𝒟₀ = (μ + d) / (B / μ)`, the death rate
`μ + d` of an infective divided by the size `B / μ` of the disease-free population.

Source: D. Denu, S. Ngoma and R. B. Salako, "Analysis of a time-delayed HIV/AIDS epidemic model with
education campaigns", arXiv:2101.05925v2 (2021), Section 1.2, equation (1.8). -/
noncomputable def D₀ : ℝ := (p.μ + p.d) / (p.B / p.μ)

/-- **Delayed HIV/AIDS model: solutions.** `(S₀, S₁, S₂, Z, I)` solves the subsystem (1.2) of the
delayed HIV/AIDS model without the removed class: the five functions are continuous on `ℝ`, and
at every `t ≥ 0` their right derivatives are
`S₀'(t) = B - γ S₀(t) Z(t) - β₀ S₀(t) I(t - u) - μ S₀(t)`,
`Sⱼ'(t) = γⱼ S₀(t) Z(t) - βⱼ Sⱼ(t) I(t - u) - μ Sⱼ(t)` for `j = 1, 2`,
`Z'(t) = q I(t) - η Z(t)` and
`I'(t) = β₀ S₀(t) I(t - u) + β₁ S₁(t) I(t - u) + β₂ S₂(t) I(t - u) - μ I(t) - d I(t)`,
with `γ = γ₀ + γ₁ + γ₂` (`Params.γ`). The values of `I` on `[-u, 0]` are its initial history;
the values of the other functions before `0` do not enter.

Source: D. Denu, S. Ngoma and R. B. Salako, "Analysis of a time-delayed HIV/AIDS epidemic model with
education campaigns", arXiv:2101.05925v2 (2021), Section 1.2, system (1.2) with initial conditions
(1.3). -/
structure IsSolution (S₀ S₁ S₂ Z I : ℝ → ℝ) : Prop where
  continuous_S₀ : Continuous S₀
  continuous_S₁ : Continuous S₁
  continuous_S₂ : Continuous S₂
  continuous_Z : Continuous Z
  continuous_I : Continuous I
  hasDerivWithinAt_S₀ : ∀ t, 0 ≤ t → HasDerivWithinAt S₀
    (p.B - p.γ * S₀ t * Z t - p.β₀ * S₀ t * I (t - p.u) - p.μ * S₀ t) (Ici t) t
  hasDerivWithinAt_S₁ : ∀ t, 0 ≤ t → HasDerivWithinAt S₁
    (p.γ₁ * S₀ t * Z t - p.β₁ * S₁ t * I (t - p.u) - p.μ * S₁ t) (Ici t) t
  hasDerivWithinAt_S₂ : ∀ t, 0 ≤ t → HasDerivWithinAt S₂
    (p.γ₂ * S₀ t * Z t - p.β₂ * S₂ t * I (t - p.u) - p.μ * S₂ t) (Ici t) t
  hasDerivWithinAt_Z : ∀ t, 0 ≤ t → HasDerivWithinAt Z (p.q * I t - p.η * Z t) (Ici t) t
  hasDerivWithinAt_I : ∀ t, 0 ≤ t → HasDerivWithinAt I
    (p.β₀ * S₀ t * I (t - p.u) + p.β₁ * S₁ t * I (t - p.u) + p.β₂ * S₂ t * I (t - p.u) -
      p.μ * I t - p.d * I t) (Ici t) t

/-- **Delayed HIV/AIDS model: equilibria.** `(s₀, s₁, s₂, z, i)` is an equilibrium of (1.2): the
right-hand sides of `IsSolution` vanish at the constant state,
`B - γ s₀ z - β₀ s₀ i - μ s₀ = 0`, `γⱼ s₀ z - βⱼ sⱼ i - μ sⱼ = 0` for `j = 1, 2`,
`q i - η z = 0` and `β₀ s₀ i + β₁ s₁ i + β₂ s₂ i - μ i - d i = 0`.

Source: D. Denu, S. Ngoma and R. B. Salako, "Analysis of a time-delayed HIV/AIDS epidemic model with
education campaigns", arXiv:2101.05925v2 (2021), Section 3, first paragraph. -/
def IsEquilibrium (s₀ s₁ s₂ z i : ℝ) : Prop :=
  p.B - p.γ * s₀ * z - p.β₀ * s₀ * i - p.μ * s₀ = 0 ∧
    p.γ₁ * s₀ * z - p.β₁ * s₁ * i - p.μ * s₁ = 0 ∧
    p.γ₂ * s₀ * z - p.β₂ * s₂ * i - p.μ * s₂ = 0 ∧
    p.q * i - p.η * z = 0 ∧
    p.β₀ * s₀ * i + p.β₁ * s₁ * i + p.β₂ * s₂ * i - p.μ * i - p.d * i = 0

/-- **Delayed HIV/AIDS model: general susceptibles at an equilibrium.**
`S̃₀(I) = B / (μ + b₀ I)` with `b₀ = β₀ + (q / η) γ` (`Params.b₀`).

Source: D. Denu, S. Ngoma and R. B. Salako, "Analysis of a time-delayed HIV/AIDS epidemic model with
education campaigns", arXiv:2101.05925v2 (2021), Section 1.2, equation (1.6). -/
noncomputable def eqS₀ (i : ℝ) : ℝ := p.B / (p.μ + p.b₀ * i)

/-- **Delayed HIV/AIDS model: abstaining susceptibles at an equilibrium.**
`S̃₁(I) = q γ₁ I B / (η (μ + β₁ I) (μ + b₀ I))`.

Source: D. Denu, S. Ngoma and R. B. Salako, "Analysis of a time-delayed HIV/AIDS epidemic model with
education campaigns", arXiv:2101.05925v2 (2021), Section 1.2, equation (1.6). -/
noncomputable def eqS₁ (i : ℝ) : ℝ :=
  p.q * p.γ₁ * i * p.B / (p.η * (p.μ + p.β₁ * i) * (p.μ + p.b₀ * i))

/-- **Delayed HIV/AIDS model: condom-using susceptibles at an equilibrium.**
`S̃₂(I) = q γ₂ I B / (η (μ + β₂ I) (μ + b₀ I))`.

Source: D. Denu, S. Ngoma and R. B. Salako, "Analysis of a time-delayed HIV/AIDS epidemic model with
education campaigns", arXiv:2101.05925v2 (2021), Section 1.2, equation (1.6). -/
noncomputable def eqS₂ (i : ℝ) : ℝ :=
  p.q * p.γ₂ * i * p.B / (p.η * (p.μ + p.β₂ * i) * (p.μ + p.b₀ * i))

/-- **Delayed HIV/AIDS model: campaign information at an equilibrium.** `Z̃(I) = q I / η`.

Source: D. Denu, S. Ngoma and R. B. Salako, "Analysis of a time-delayed HIV/AIDS epidemic model with
education campaigns", arXiv:2101.05925v2 (2021), Section 1.2, equation (1.6). -/
noncomputable def eqZ (i : ℝ) : ℝ := p.q * i / p.η

/-- **Delayed HIV/AIDS model: endemic equilibrium function.**
`G(I) = β₀ B / (μ + b₀ I) + (B q / η) (H₁(I) + H₂(I))` with
`Hⱼ(I) = βⱼ γⱼ I / ((μ + βⱼ I) (μ + b₀ I))` for `j = 1, 2` and `b₀ = β₀ + (q / η) γ`
(`Params.b₀`).

Source: D. Denu, S. Ngoma and R. B. Salako, "Analysis of a time-delayed HIV/AIDS epidemic model with
education campaigns", arXiv:2101.05925v2 (2021), Section 1.2, equation (1.10). -/
noncomputable def G (i : ℝ) : ℝ :=
  p.β₀ * p.B / (p.μ + p.b₀ * i) +
    p.B * p.q / p.η * (p.β₁ * p.γ₁ * i / ((p.μ + p.β₁ * i) * (p.μ + p.b₀ * i)) +
      p.β₂ * p.γ₂ * i / ((p.μ + p.β₂ * i) * (p.μ + p.b₀ * i)))

/-- **Delayed HIV/AIDS model: characteristic matrix at a state.** For a state
`(s₀, s₁, s₂, z, i)` and `ζ ∈ ℂ`, the matrix `𝓜_u(ζ)` of the linearization of (1.2) at that
state, in the variable order `(S₀, S₁, S₂, Z, I)`, with `E = e^{-ζ u}`: its rows are
`(-(μ + β₀ i + γ z), 0, 0, -γ s₀, -β₀ s₀ E)`,
`(γ₁ z, -(μ + β₁ i), 0, γ₁ s₀, -β₁ s₁ E)`,
`(γ₂ z, 0, -(μ + β₂ i), γ₂ s₀, -β₂ s₂ E)`,
`(0, 0, 0, -η, q)` and
`(β₀ i, β₁ i, β₂ i, 0, (β₀ s₀ + β₁ s₁ + β₂ s₂) E - (μ + d))`.
The delayed entries carry the factor `E` because the linearized equations read `I` at `t - u`.

Source: D. Denu, S. Ngoma and R. B. Salako, "Analysis of a time-delayed HIV/AIDS epidemic model with
education campaigns", arXiv:2101.05925v2 (2021), Section 3, the linearized system (3.1) and the
matrix in (3.2). -/
noncomputable def charMatrix (s₀ s₁ s₂ z i : ℝ) (ζ : ℂ) : Matrix (Fin 5) (Fin 5) ℂ :=
  !![-((p.μ : ℂ) + p.β₀ * i + p.γ * z), 0, 0, -((p.γ : ℂ) * s₀),
      -((p.β₀ : ℂ) * s₀) * Complex.exp (-(ζ * p.u));
    (p.γ₁ : ℂ) * z, -((p.μ : ℂ) + p.β₁ * i), 0, (p.γ₁ : ℂ) * s₀,
      -((p.β₁ : ℂ) * s₁) * Complex.exp (-(ζ * p.u));
    (p.γ₂ : ℂ) * z, 0, -((p.μ : ℂ) + p.β₂ * i), (p.γ₂ : ℂ) * s₀,
      -((p.β₂ : ℂ) * s₂) * Complex.exp (-(ζ * p.u));
    0, 0, 0, -(p.η : ℂ), (p.q : ℂ);
    (p.β₀ : ℂ) * i, (p.β₁ : ℂ) * i, (p.β₂ : ℂ) * i, 0,
      ((p.β₀ : ℂ) * s₀ + p.β₁ * s₁ + p.β₂ * s₂) * Complex.exp (-(ζ * p.u)) - (p.μ + p.d)]

/-- **Delayed HIV/AIDS model: characteristic function at a state.**
`P_u(ζ) = det (ζ 𝟙 - 𝓜_u(ζ))` for the characteristic matrix `𝓜_u` (`Params.charMatrix`).

Source: D. Denu, S. Ngoma and R. B. Salako, "Analysis of a time-delayed HIV/AIDS epidemic model with
education campaigns", arXiv:2101.05925v2 (2021), Section 3, equation (3.2). -/
noncomputable def charFun (s₀ s₁ s₂ z i : ℝ) (ζ : ℂ) : ℂ :=
  (ζ • (1 : Matrix (Fin 5) (Fin 5) ℂ) - p.charMatrix s₀ s₁ s₂ z i ζ).det

/-- **Delayed HIV/AIDS model: linear stability.** The state `(s₀, s₁, s₂, z, i)` is linearly
stable: every root `ζ ∈ ℂ` of its characteristic function `P_u(ζ) = 0` (`Params.charFun`) has
negative real part.

Source: D. Denu, S. Ngoma and R. B. Salako, "Analysis of a time-delayed HIV/AIDS epidemic model with
education campaigns", arXiv:2101.05925v2 (2021), Section 3, Lemma 3.1 and its proof. -/
def IsLinearlyStable (s₀ s₁ s₂ z i : ℝ) : Prop :=
  ∀ ζ : ℂ, p.charFun s₀ s₁ s₂ z i ζ = 0 → ζ.re < 0

/-- **Delayed HIV/AIDS model: the phase set `𝒳_u`.** The state `(s₀, s₁, s₂, z)` with infected
history `φ` lies in `𝒳_u`: `s₀, s₁, s₂, z ≥ 0`, `φ ≥ 0` on `[-u, 0]`,
`s₀ + s₁ + s₂ + φ(0) ≤ B / μ` and `z ≤ q B / (μ η)`.

Source: D. Denu, S. Ngoma and R. B. Salako, "Analysis of a time-delayed HIV/AIDS epidemic model with
education campaigns", arXiv:2101.05925v2 (2021), Section 1.2, the set `𝒳_u` after (1.5). -/
def InPhaseSet (s₀ s₁ s₂ z : ℝ) (φ : ℝ → ℝ) : Prop :=
  0 ≤ s₀ ∧ 0 ≤ s₁ ∧ 0 ≤ s₂ ∧ 0 ≤ z ∧ (∀ θ ∈ Icc (-p.u) 0, 0 ≤ φ θ) ∧
    s₀ + s₁ + s₂ + φ 0 ≤ p.B / p.μ ∧ z ≤ p.q * p.B / (p.μ * p.η)

variable {p}

/-! ### Thresholds -/

/-- **Threshold in terms of the critical death rate.** For admissible parameters
(`Params.Admissible`), `R₀ > 1` (`Params.R₀`) if and only if `β₀ > 𝒟₀` (`Params.D₀`).

Source: D. Denu, S. Ngoma and R. B. Salako, "Analysis of a time-delayed HIV/AIDS epidemic model with
education campaigns", arXiv:2101.05925v2 (2021), Section 1.2, after (1.8). -/
theorem one_lt_R₀_iff (hp : p.Admissible) : 1 < p.R₀ ↔ p.D₀ < p.β₀ := by
  have hB := hp.B_pos; have hμ := hp.μ_pos; have hd := hp.d_pos
  rw [R₀, D₀, one_lt_div (by positivity), div_lt_iff₀ (by positivity), mul_div_assoc',
    lt_div_iff₀ hμ]
  constructor <;> intro h <;> linarith

/-! ### Equilibria -/

/-- **Constant solutions of the delayed HIV/AIDS model are its equilibria.** For every state
`(s₀, s₁, s₂, z, i)`, the constant functions with these values solve the model
(`Params.IsSolution`) if and only if the state is an equilibrium (`Params.IsEquilibrium`).

Source: D. Denu, S. Ngoma and R. B. Salako, "Analysis of a time-delayed HIV/AIDS epidemic model with
education campaigns", arXiv:2101.05925v2 (2021), Section 3, first paragraph. -/
theorem isSolution_const_iff (s₀ s₁ s₂ z i : ℝ) :
    p.IsSolution (fun _ => s₀) (fun _ => s₁) (fun _ => s₂) (fun _ => z) (fun _ => i) ↔
      p.IsEquilibrium s₀ s₁ s₂ z i := by
  constructor
  · intro h
    have hu : UniqueDiffWithinAt ℝ (Ici (0 : ℝ)) 0 := uniqueDiffWithinAt_Ici 0
    have h1 := hu.eq_deriv _ (h.hasDerivWithinAt_S₀ 0 le_rfl) (hasDerivWithinAt_const _ _ s₀)
    have h2 := hu.eq_deriv _ (h.hasDerivWithinAt_S₁ 0 le_rfl) (hasDerivWithinAt_const _ _ s₁)
    have h3 := hu.eq_deriv _ (h.hasDerivWithinAt_S₂ 0 le_rfl) (hasDerivWithinAt_const _ _ s₂)
    have h4 := hu.eq_deriv _ (h.hasDerivWithinAt_Z 0 le_rfl) (hasDerivWithinAt_const _ _ z)
    have h5 := hu.eq_deriv _ (h.hasDerivWithinAt_I 0 le_rfl) (hasDerivWithinAt_const _ _ i)
    exact ⟨h1, h2, h3, h4, h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨continuous_const, continuous_const, continuous_const, continuous_const,
      continuous_const, fun t _ => ?_, fun t _ => ?_, fun t _ => ?_, fun t _ => ?_,
      fun t _ => ?_⟩
    · rw [h1]; exact hasDerivWithinAt_const _ _ _
    · rw [h2]; exact hasDerivWithinAt_const _ _ _
    · rw [h3]; exact hasDerivWithinAt_const _ _ _
    · rw [h4]; exact hasDerivWithinAt_const _ _ _
    · rw [h5]; exact hasDerivWithinAt_const _ _ _

/-- **Positivity of the removal coefficient.** For admissible parameters (`Params.Admissible`),
`b₀ = β₀ + (q / η) γ > 0` (`Params.b₀`).

Source: D. Denu, S. Ngoma and R. B. Salako, "Analysis of a time-delayed HIV/AIDS epidemic model with
education campaigns", arXiv:2101.05925v2 (2021), Section 1.2, after (1.6). -/
theorem b₀_pos (hp : p.Admissible) : 0 < p.b₀ := by
  have := hp.β₀_pos; have := hp.q_pos; have := hp.η_pos; have := hp.γ₀_pos
  have := hp.γ₁_pos; have := hp.γ₂_pos
  unfold b₀ γ; positivity

/-- **Positivity of the equilibrium denominator.** For admissible parameters
(`Params.Admissible`) and `i ≥ 0`, `μ + b₀ i > 0` (`Params.b₀`).

Source: D. Denu, S. Ngoma and R. B. Salako, "Analysis of a time-delayed HIV/AIDS epidemic model with
education campaigns", arXiv:2101.05925v2 (2021), Section 1.2, equation (1.6). -/
theorem denom_pos (hp : p.Admissible) {i : ℝ} (hi : 0 ≤ i) : 0 < p.μ + p.b₀ * i := by
  have := hp.μ_pos; have := b₀_pos hp; positivity

/-- **`G` is the force of infection at the candidate equilibrium.** For every `I`,
`G(I) = β₀ S̃₀(I) + β₁ S̃₁(I) + β₂ S̃₂(I)` (`Params.G`, `Params.eqS₀`, `Params.eqS₁`,
`Params.eqS₂`).

Source: D. Denu, S. Ngoma and R. B. Salako, "Analysis of a time-delayed HIV/AIDS epidemic model with
education campaigns", arXiv:2101.05925v2 (2021), Section 1.2, equations (1.6) and (1.10), and
Section 4, after (4.1). -/
theorem G_eq (i : ℝ) : p.G i = p.β₀ * p.eqS₀ i + p.β₁ * p.eqS₁ i + p.β₂ * p.eqS₂ i := by
  simp only [G, eqS₀, eqS₁, eqS₂, div_eq_mul_inv, mul_inv]; ring

private theorem b₀_mul_η (hp : p.Admissible) : p.b₀ * p.η = p.β₀ * p.η + p.q * p.γ := by
  have := hp.η_pos.ne'
  unfold b₀; field_simp

/-- **Equilibria of the delayed HIV/AIDS model are determined by their infected level.** Let the
parameters be admissible (`Params.Admissible`) and `i ≥ 0`. Then `(s₀, s₁, s₂, z, i)` is an
equilibrium (`Params.IsEquilibrium`) if and only if `s₀ = B / (μ + b₀ i)`,
`sⱼ = q γⱼ i B / (η (μ + βⱼ i) (μ + b₀ i))` for `j = 1, 2`, `z = q i / η`, and either `i = 0` or
`G(i) = μ + d` (`Params.eqS₀`, `Params.eqS₁`, `Params.eqS₂`, `Params.eqZ`, `Params.G`).

Source: D. Denu, S. Ngoma and R. B. Salako, "Analysis of a time-delayed HIV/AIDS epidemic model with
education campaigns", arXiv:2101.05925v2 (2021), Section 1.2, equations (1.6), (1.9) and (1.10), and
Section 4, after (4.1). -/
theorem isEquilibrium_iff (hp : p.Admissible) {s₀ s₁ s₂ z i : ℝ} (hi : 0 ≤ i) :
    p.IsEquilibrium s₀ s₁ s₂ z i ↔
      s₀ = p.eqS₀ i ∧ s₁ = p.eqS₁ i ∧ s₂ = p.eqS₂ i ∧ z = p.eqZ i ∧
        (i = 0 ∨ p.G i = p.μ + p.d) := by
  have hη := hp.η_pos
  have hD := denom_pos hp hi
  have hD1 : 0 < p.μ + p.β₁ * i := by have := hp.μ_pos; have := hp.β₁_pos; positivity
  have hD2 : 0 < p.μ + p.β₂ * i := by have := hp.μ_pos; have := hp.β₂_pos; positivity
  have hb := b₀_mul_η hp
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have hz : z = p.eqZ i := by
      rw [eqZ, eq_div_iff hη.ne']; linear_combination (-1 : ℝ) * h4
    have hs₀' : s₀ * (p.μ + p.b₀ * i) = p.B := by
      have h : p.η * (s₀ * (p.μ + p.b₀ * i) - p.B) = 0 := by
        linear_combination (-p.η) * h1 + p.γ * s₀ * h4 + s₀ * i * hb
      have := (mul_eq_zero.1 h).resolve_left hη.ne'
      linarith
    have hs₀ : s₀ = p.eqS₀ i := by rw [eqS₀, eq_div_iff hD.ne', hs₀']
    have hs₁ : s₁ = p.eqS₁ i := by
      rw [eqS₁, eq_div_iff (by positivity)]
      linear_combination (-(p.η * (p.μ + p.b₀ * i))) * h2 + (p.γ₁ * p.η * z) * hs₀' -
        (p.γ₁ * p.B) * h4
    have hs₂ : s₂ = p.eqS₂ i := by
      rw [eqS₂, eq_div_iff (by positivity)]
      linear_combination (-(p.η * (p.μ + p.b₀ * i))) * h3 +
        (p.γ₂ * p.η * z) * hs₀' - (p.γ₂ * p.B) * h4
    refine ⟨hs₀, hs₁, hs₂, hz, ?_⟩
    have h5' : i * (p.β₀ * s₀ + p.β₁ * s₁ + p.β₂ * s₂ - (p.μ + p.d)) = 0 := by
      linear_combination h5
    rcases mul_eq_zero.1 h5' with h | h
    · exact Or.inl h
    · right; rw [G_eq, ← hs₀, ← hs₁, ← hs₂]; linarith
  · rintro ⟨rfl, rfl, rfl, rfl, hcase⟩
    have e0 : p.eqS₀ i * (p.μ + p.b₀ * i) = p.B := by
      unfold eqS₀; field_simp
    have ez : p.η * p.eqZ i = p.q * i := by unfold eqZ; field_simp
    have hc1 : p.μ + i * p.β₁ ≠ 0 := by rw [mul_comm]; exact hD1.ne'
    have hc2 : p.μ + i * p.β₂ ≠ 0 := by rw [mul_comm]; exact hD2.ne'
    have hc0 : p.μ + i * p.b₀ ≠ 0 := by rw [mul_comm]; exact hD.ne'
    have e1 : p.eqS₁ i * (p.μ + p.β₁ * i) = p.γ₁ * p.eqS₀ i * p.eqZ i := by
      unfold eqS₁ eqS₀ eqZ; field_simp
    have e2 : p.eqS₂ i * (p.μ + p.β₂ * i) = p.γ₂ * p.eqS₀ i * p.eqZ i := by
      unfold eqS₂ eqS₀ eqZ; field_simp
    refine ⟨?_, by linear_combination (-1 : ℝ) * e1, by linear_combination (-1 : ℝ) * e2,
      by linear_combination (-1 : ℝ) * ez, ?_⟩
    · have h : p.η * (p.B - p.γ * p.eqS₀ i * p.eqZ i - p.β₀ * p.eqS₀ i * i -
          p.μ * p.eqS₀ i) = 0 := by
        linear_combination (-p.η) * e0 - p.γ * p.eqS₀ i * ez + p.eqS₀ i * i * hb
      exact (mul_eq_zero.1 h).resolve_left hη.ne'
    · rcases hcase with h | h
      · subst h; ring
      · rw [G_eq] at h; linear_combination i * h

/-- **Equilibria without infection.** For admissible parameters (`Params.Admissible`),
`(s₀, s₁, s₂, z, 0)` is an equilibrium (`Params.IsEquilibrium`) if and only if `s₀ = B / μ` and
`s₁ = s₂ = z = 0`.

Source: D. Denu, S. Ngoma and R. B. Salako, "Analysis of a time-delayed HIV/AIDS epidemic model with
education campaigns", arXiv:2101.05925v2 (2021), Section 1.2, the disease-free equilibrium `E⁰`
after (1.5). -/
theorem isEquilibrium_zero_iff (hp : p.Admissible) {s₀ s₁ s₂ z : ℝ} :
    p.IsEquilibrium s₀ s₁ s₂ z 0 ↔ s₀ = p.B / p.μ ∧ s₁ = 0 ∧ s₂ = 0 ∧ z = 0 := by
  rw [isEquilibrium_iff hp le_rfl]
  simp [eqS₀, eqS₁, eqS₂, eqZ]

/-- **The disease-free equilibrium.** For admissible parameters (`Params.Admissible`),
`E⁰ = (B / μ, 0, 0, 0, 0)` is an equilibrium (`Params.IsEquilibrium`).

Source: D. Denu, S. Ngoma and R. B. Salako, "Analysis of a time-delayed HIV/AIDS epidemic model with
education campaigns", arXiv:2101.05925v2 (2021), Section 1.2, the disease-free equilibrium `E⁰`
after (1.5). -/
theorem isEquilibrium_diseaseFree (hp : p.Admissible) : p.IsEquilibrium (p.B / p.μ) 0 0 0 0 :=
  (isEquilibrium_zero_iff hp).2 ⟨rfl, rfl, rfl, rfl⟩

private noncomputable def endemicGap (p : Params) (i : ℝ) : ℝ :=
  p.B * (p.β₀ + p.q / p.η * (p.β₁ * p.γ₁ * i / (p.μ + p.β₁ * i) +
    p.β₂ * p.γ₂ * i / (p.μ + p.β₂ * i))) - (p.μ + p.d) * (p.μ + p.b₀ * i)

private noncomputable def endemicSlope (p : Params) (i : ℝ) : ℝ :=
  (p.B * p.β₀ - (p.μ + p.d) * p.μ) / i +
    p.B * (p.q / p.η) * (p.β₁ * p.γ₁ / (p.μ + p.β₁ * i) + p.β₂ * p.γ₂ / (p.μ + p.β₂ * i))

private theorem G_sub_eq (hp : p.Admissible) {i : ℝ} (hi : 0 ≤ i) :
    p.G i - (p.μ + p.d) = endemicGap p i / (p.μ + p.b₀ * i) := by
  have hη := hp.η_pos.ne'
  have hD := (denom_pos hp hi).ne'
  have hD1 : p.μ + p.β₁ * i ≠ 0 := by have := hp.μ_pos; have := hp.β₁_pos; positivity
  have hD2 : p.μ + p.β₂ * i ≠ 0 := by have := hp.μ_pos; have := hp.β₂_pos; positivity
  unfold G endemicGap
  field_simp

private theorem endemicGap_eq (hp : p.Admissible) {i : ℝ} (hi : 0 < i) :
    endemicGap p i = i * (endemicSlope p i - (p.μ + p.d) * p.b₀) := by
  have hη := hp.η_pos.ne'
  have hD1 : p.μ + p.β₁ * i ≠ 0 := by have := hp.μ_pos; have := hp.β₁_pos; positivity
  have hD2 : p.μ + p.β₂ * i ≠ 0 := by have := hp.μ_pos; have := hp.β₂_pos; positivity
  unfold endemicGap endemicSlope
  field_simp
  ring

private theorem D₀_lt_iff (hp : p.Admissible) : p.D₀ < p.β₀ ↔ (p.μ + p.d) * p.μ < p.B * p.β₀ := by
  have hB := hp.B_pos; have hμ := hp.μ_pos
  rw [D₀, div_div_eq_mul_div, div_lt_iff₀ hB, mul_comm p.β₀]

private theorem strictAntiOn_endemicSlope (hp : p.Admissible) (h : p.D₀ < p.β₀) :
    StrictAntiOn (endemicSlope p) (Ioi 0) := by
  have hA : 0 < p.B * p.β₀ - (p.μ + p.d) * p.μ := by linarith [(D₀_lt_iff hp).1 h]
  have hμ := hp.μ_pos
  intro x hx y hy hxy
  have hx' : 0 < x := hx
  have h1 : (p.B * p.β₀ - (p.μ + p.d) * p.μ) / y < (p.B * p.β₀ - (p.μ + p.d) * p.μ) / x :=
    div_lt_div_of_pos_left hA hx' hxy
  have h2 : p.β₁ * p.γ₁ / (p.μ + p.β₁ * y) ≤ p.β₁ * p.γ₁ / (p.μ + p.β₁ * x) := by
    have := hp.β₁_pos; have := hp.γ₁_pos
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  have h3 : p.β₂ * p.γ₂ / (p.μ + p.β₂ * y) ≤ p.β₂ * p.γ₂ / (p.μ + p.β₂ * x) := by
    have := hp.β₂_pos; have := hp.γ₂_pos
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  have hc : 0 ≤ p.B * (p.q / p.η) := by
    have := hp.B_pos; have := hp.q_pos; have := hp.η_pos; positivity
  unfold endemicSlope
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add h2 h3) hc]

/-- **Unique positive root of `G(I) = μ + d` when `β₀ > 𝒟₀`.** Let the parameters be
admissible (`Params.Admissible`) and `β₀ > 𝒟₀` (`Params.D₀`). Then the equation `G(I) = μ + d`
(`Params.G`) has exactly one root `I > 0`.

Source: D. Denu, S. Ngoma and R. B. Salako, "Analysis of a time-delayed HIV/AIDS epidemic model with
education campaigns", arXiv:2101.05925v2 (2021), Theorem 4.2 (iv). -/
theorem existsUnique_G_eq (hp : p.Admissible) (h : p.D₀ < p.β₀) :
    ∃! i, 0 < i ∧ p.G i = p.μ + p.d := by
  have hA : 0 < p.B * p.β₀ - (p.μ + p.d) * p.μ := by linarith [(D₀_lt_iff hp).1 h]
  have hB := hp.B_pos; have hμ := hp.μ_pos; have hd := hp.d_pos; have hq := hp.q_pos
  have hη := hp.η_pos; have hb₀ := b₀_pos hp
  have hγ₁ := hp.γ₁_pos; have hγ₂ := hp.γ₂_pos; have hβ₁ := hp.β₁_pos; have hβ₂ := hp.β₂_pos
  have hβ₀ := hp.β₀_pos
  -- a root of `G = μ + d` with `i > 0` is a zero of the gap
  have root_iff : ∀ i, 0 < i → (p.G i = p.μ + p.d ↔ endemicSlope p i = (p.μ + p.d) * p.b₀) := by
    intro i hi
    rw [← sub_eq_zero, G_sub_eq hp hi.le, div_eq_zero_iff, endemicGap_eq hp hi]
    simp [hi.ne', (denom_pos hp hi.le).ne', sub_eq_zero]
  set M := (p.B * p.β₀ + p.B * (p.q / p.η) * (p.γ₁ + p.γ₂)) / ((p.μ + p.d) * p.b₀) with hM
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have hcont : ContinuousOn (endemicGap p) (Icc 0 M) := by
    unfold endemicGap
    refine ContinuousOn.sub (continuousOn_const.mul (continuousOn_const.add
      (continuousOn_const.mul (ContinuousOn.add ?_ ?_)))) (by fun_prop)
    · exact (by fun_prop : Continuous fun i : ℝ => p.β₁ * p.γ₁ * i).continuousOn.div
        (by fun_prop) fun x hx => (by have := hx.1; positivity : (0 : ℝ) < _).ne'
    · exact (by fun_prop : Continuous fun i : ℝ => p.β₂ * p.γ₂ * i).continuousOn.div
        (by fun_prop) fun x hx => (by have := hx.1; positivity : (0 : ℝ) < _).ne'
  have hf0 : endemicGap p 0 = p.B * p.β₀ - (p.μ + p.d) * p.μ := by
    simp [endemicGap]
  have hfM : endemicGap p M < 0 := by
    have k1 : p.β₁ * p.γ₁ * M / (p.μ + p.β₁ * M) ≤ p.γ₁ := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have k2 : p.β₂ * p.γ₂ * M / (p.μ + p.β₂ * M) ≤ p.γ₂ := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have hMb : (p.μ + p.d) * p.b₀ * M = p.B * p.β₀ + p.B * (p.q / p.η) * (p.γ₁ + p.γ₂) := by
      rw [hM]; field_simp
    have hc : 0 ≤ p.B * (p.q / p.η) := by positivity
    unfold endemicGap
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add k1 k2) hc]
  obtain ⟨i, hiM, hfi⟩ := intermediate_value_Icc' hM0 hcont ⟨hfM.le, by rw [hf0]; exact hA.le⟩
  have hi0 : 0 < i := by
    rcases hiM.1.lt_or_eq with h' | h'
    · exact h'
    · rw [← h', hf0] at hfi; linarith
  have hGi : p.G i = p.μ + p.d := by
    have := G_sub_eq hp hi0.le
    rw [hfi, zero_div, sub_eq_zero] at this
    exact this
  refine ⟨i, ⟨hi0, hGi⟩, fun j ⟨hj0, hGj⟩ => ?_⟩
  exact strictAntiOn_endemicSlope hp h |>.injOn hj0 hi0
    (((root_iff j hj0).1 hGj).trans ((root_iff i hi0).1 hGi).symm)

/-- **Unique endemic equilibrium of the delayed HIV/AIDS model.** Let the parameters be admissible
(`Params.Admissible`) and `β₀ > 𝒟₀` (`Params.D₀`). Then there is `I* > 0` with
`G(I*) = μ + d` (`Params.G`) such that `E* = (S₀*, S₁*, S₂*, Z*, I*)` with `S₀* = B / (μ + b₀ I*)`,
`Sⱼ* = q γⱼ I* B / (η (μ + βⱼ I*) (μ + b₀ I*))` and `Z* = q I* / η` is an equilibrium
(`Params.IsEquilibrium`), and every equilibrium with a positive infected component is `E*`.

Source: D. Denu, S. Ngoma and R. B. Salako, "Analysis of a time-delayed HIV/AIDS epidemic model with
education campaigns", arXiv:2101.05925v2 (2021), Section 1.2, Theorem 1.2 with (1.6), (1.9) and
(1.10). -/
theorem existsUnique_endemicEquilibrium (hp : p.Admissible) (h : p.D₀ < p.β₀) :
    ∃ i, 0 < i ∧ p.G i = p.μ + p.d ∧
      p.IsEquilibrium (p.eqS₀ i) (p.eqS₁ i) (p.eqS₂ i) (p.eqZ i) i ∧
      ∀ s₀ s₁ s₂ z i', p.IsEquilibrium s₀ s₁ s₂ z i' → 0 < i' →
        i' = i ∧ s₀ = p.eqS₀ i ∧ s₁ = p.eqS₁ i ∧ s₂ = p.eqS₂ i ∧ z = p.eqZ i := by
  obtain ⟨i, ⟨hi, hG⟩, huniq⟩ := existsUnique_G_eq hp h
  refine ⟨i, hi, hG, (isEquilibrium_iff hp hi.le).2 ⟨rfl, rfl, rfl, rfl, Or.inr hG⟩, ?_⟩
  intro s₀ s₁ s₂ z i' he hi'
  obtain ⟨h0, h1, h2, h3, h4⟩ := (isEquilibrium_iff hp hi'.le).1 he
  have hGi' : p.G i' = p.μ + p.d := h4.resolve_left hi'.ne'
  obtain rfl := huniq i' ⟨hi', hGi'⟩
  exact ⟨rfl, h0, h1, h2, h3⟩

/-! ### Linear stability of the disease-free equilibrium -/

/-- **Characteristic function at the disease-free equilibrium.** At `E⁰ = (B / μ, 0, 0, 0, 0)` the
characteristic function (`Params.charFun`) factors as
`P_u(ζ) = (ζ + (μ + d) - β₀ (B / μ) e^{-ζ u}) (ζ + μ)³ (ζ + η)`.

Source: D. Denu, S. Ngoma and R. B. Salako, "Analysis of a time-delayed HIV/AIDS epidemic model with
education campaigns", arXiv:2101.05925v2 (2021), Section 3, equation (3.3). -/
theorem charFun_diseaseFree (ζ : ℂ) :
    p.charFun (p.B / p.μ) 0 0 0 0 ζ =
      (ζ + ((p.μ : ℂ) + p.d) - p.β₀ * (p.B / p.μ) * Complex.exp (-(ζ * p.u))) * (ζ + p.μ) ^ 3 *
        (ζ + p.η) := by
  unfold charFun
  rw [Matrix.det_of_isUpperTriangular]
  · simp [Fin.prod_univ_five, charMatrix]
    ring
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [charMatrix] at hij ⊢

/-- **Linear stability of the disease-free equilibrium.** Let the parameters be admissible
(`Params.Admissible`). For every delay `u ≥ 0`, the disease-free equilibrium
`E⁰ = (B / μ, 0, 0, 0, 0)` is linearly stable (`Params.IsLinearlyStable`) if and only if
`β₀ < 𝒟₀` (`Params.D₀`).

Source: D. Denu, S. Ngoma and R. B. Salako, "Analysis of a time-delayed HIV/AIDS epidemic model with
education campaigns", arXiv:2101.05925v2 (2021), Section 1.2, Theorem 1.1 (first statement), and
Section 3, Lemma 3.1. -/
theorem isLinearlyStable_diseaseFree_iff (hp : p.Admissible) :
    p.IsLinearlyStable (p.B / p.μ) 0 0 0 0 ↔ p.β₀ < p.D₀ := by
  have hB := hp.B_pos; have hμ := hp.μ_pos; have hd := hp.d_pos; have hη := hp.η_pos
  have hβ₀ := hp.β₀_pos
  have hthr : p.β₀ < p.D₀ ↔ p.β₀ * (p.B / p.μ) < p.μ + p.d := by
    rw [D₀, lt_div_iff₀ (by positivity)]
  rw [hthr, ← MathlibExt.Analysis.ODE.ScalarDelayCharacteristic.forall_re_neg_iff
    (a := p.β₀ * (p.B / p.μ)) (c := p.μ + p.d) hp.u_nonneg (by positivity)]
  constructor
  · intro hst ζ hζ
    apply hst ζ
    push_cast at hζ
    rw [charFun_diseaseFree, hζ, zero_mul, zero_mul]
  · intro hroots ζ hζ
    rw [charFun_diseaseFree] at hζ
    rcases mul_eq_zero.1 hζ with h1 | h3
    · rcases mul_eq_zero.1 h1 with h1 | h2
      · exact hroots ζ (by push_cast; exact h1)
      · have h : ζ = -p.μ := eq_neg_of_add_eq_zero_left ((pow_eq_zero_iff (by norm_num)).1 h2)
        rw [h]; simp; linarith
    · have h : ζ = -p.η := eq_neg_of_add_eq_zero_left h3
      rw [h]; simp; linarith

/-! ### Solutions -/

/-- **Forward invariance of the phase set.** Let the parameters be admissible
(`Params.Admissible`), let `(S₀, S₁, S₂, Z, I)` be a solution (`Params.IsSolution`) whose
components are nonnegative at every `t ≥ 0`, and let its initial state
`(S₀(0), S₁(0), S₂(0), Z(0))` with history `I` lie in `𝒳_u` (`Params.InPhaseSet`). Then for every
`t ≥ 0` the state `(S₀(t), S₁(t), S₂(t), Z(t))` with history `θ ↦ I(t + θ)` lies in `𝒳_u`.

Source: D. Denu, S. Ngoma and R. B. Salako, "Analysis of a time-delayed HIV/AIDS epidemic model with
education campaigns", arXiv:2101.05925v2 (2021), Section 1.2, (1.4), (1.5) and the set `𝒳_u` defined
after them. -/
theorem IsSolution.inPhaseSet (hp : p.Admissible) {S₀ S₁ S₂ Z I : ℝ → ℝ}
    (hx : p.IsSolution S₀ S₁ S₂ Z I)
    (hnn : ∀ t, 0 ≤ t → 0 ≤ S₀ t ∧ 0 ≤ S₁ t ∧ 0 ≤ S₂ t ∧ 0 ≤ Z t ∧ 0 ≤ I t)
    (h0 : p.InPhaseSet (S₀ 0) (S₁ 0) (S₂ 0) (Z 0) I) {t : ℝ} (ht : 0 ≤ t) :
    p.InPhaseSet (S₀ t) (S₁ t) (S₂ t) (Z t) (fun θ => I (t + θ)) := by
  have hB := hp.B_pos; have hμ := hp.μ_pos; have hd := hp.d_pos; have hη := hp.η_pos
  have hq := hp.q_pos; have hγ₀ := hp.γ₀_pos
  obtain ⟨-, -, -, -, hhist, hN0, hZ0⟩ := h0
  -- the total population `N = S₀ + S₁ + S₂ + I` has `N' = B - μ N - d I - γ₀ Z S₀ ≤ B - μ N`
  have hN : ∀ s, 0 ≤ s → S₀ s + S₁ s + S₂ s + I s ≤ p.B / p.μ := by
    intro s hs
    have := MathlibExt.Analysis.ODE.ScalarDelayCharacteristic.le_of_hasDerivWithinAt_le
      (f := fun s => S₀ s + S₁ s + S₂ s + I s) (t₀ := 0) (K := p.B) hμ
      ((((hx.continuous_S₀.add hx.continuous_S₁).add hx.continuous_S₂).add
        hx.continuous_I).continuousOn)
      (fun s hs => (((hx.hasDerivWithinAt_S₀ s hs).add (hx.hasDerivWithinAt_S₁ s hs)).add
        (hx.hasDerivWithinAt_S₂ s hs)).add (hx.hasDerivWithinAt_I s hs))
      (fun s hs => by
        obtain ⟨h0', -, -, hZ, hI⟩ := hnn s hs
        have : 0 ≤ p.γ₀ * S₀ s * Z s := by positivity
        rw [show p.γ = p.γ₀ + p.γ₁ + p.γ₂ from rfl]
        nlinarith) hs
    rw [max_eq_right (by linarith), zero_mul, add_zero] at this
    exact this
  refine ⟨(hnn t ht).1, (hnn t ht).2.1, (hnn t ht).2.2.1, (hnn t ht).2.2.2.1, ?_, ?_, ?_⟩
  · intro θ hθ
    rcases le_total 0 (t + θ) with h | h
    · exact (hnn _ h).2.2.2.2
    · exact hhist _ ⟨by linarith [hθ.1], h⟩
  · simpa using hN t ht
  · have hK : p.q * (p.B / p.μ) / p.η = p.q * p.B / (p.μ * p.η) := by
      field_simp
    have := MathlibExt.Analysis.ODE.ScalarDelayCharacteristic.le_of_hasDerivWithinAt_le
      (f := Z) (t₀ := 0) (K := p.q * (p.B / p.μ)) hη hx.continuous_Z.continuousOn
      (fun s hs => hx.hasDerivWithinAt_Z s hs)
      (fun s hs => by
        obtain ⟨h1, h2, h3, -, -⟩ := hnn s hs
        have := hN s hs
        nlinarith) ht
    rw [hK, max_eq_right (by linarith), zero_mul, add_zero] at this
    exact this

/-- **Eventual bound on the infected class.** Let the parameters be admissible
(`Params.Admissible`), let `(S₀, S₁, S₂, Z, I)` be a solution (`Params.IsSolution`) whose
components are nonnegative at every `t ≥ 0` and whose initial state with history `I` lies in
`𝒳_u` (`Params.InPhaseSet`), and let `β > 0` bound every transmission rate,
`β₀, β₁, β₂ ≤ β`. Then for every `δ > 0`, eventually `I(t) ≤ max (B / μ - (μ + d) / β) 0 + δ`.
With `Ī = limsup I`, this is `Ī (β Ī - (B / μ) (β - 𝒟₀)) ≤ 0` for `Ī ≥ 0`.

Source: D. Denu, S. Ngoma and R. B. Salako, "Analysis of a time-delayed HIV/AIDS epidemic model with
education campaigns", arXiv:2101.05925v2 (2021), Section 3, Lemma 3.2, inequality (3.5). -/
theorem IsSolution.eventually_I_le (hp : p.Admissible) {S₀ S₁ S₂ Z I : ℝ → ℝ}
    (hx : p.IsSolution S₀ S₁ S₂ Z I)
    (hnn : ∀ t, 0 ≤ t → 0 ≤ S₀ t ∧ 0 ≤ S₁ t ∧ 0 ≤ S₂ t ∧ 0 ≤ Z t ∧ 0 ≤ I t)
    (h0 : p.InPhaseSet (S₀ 0) (S₁ 0) (S₂ 0) (Z 0) I) {β : ℝ} (hβ : 0 < β)
    (hβ₀ : p.β₀ ≤ β) (hβ₁ : p.β₁ ≤ β) (hβ₂ : p.β₂ ≤ β) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t in atTop, I t ≤ max (p.B / p.μ - (p.μ + p.d) / β) 0 + δ := by
  have hμ := hp.μ_pos; have hd := hp.d_pos
  have hb₀ := hp.β₀_pos; have hb₁ := hp.β₁_pos; have hb₂ := hp.β₂_pos
  have hN : ∀ t, 0 ≤ t → S₀ t + S₁ t + S₂ t + I t ≤ p.B / p.μ := fun t ht => by
    simpa using (hx.inPhaseSet hp hnn h0 ht).2.2.2.2.2.1
  have hhist := h0.2.2.2.2.1
  have hI0 : ∀ s, -p.u ≤ s → 0 ≤ I s := by
    intro s hs
    rcases le_total 0 s with h | h
    · exact (hnn s h).2.2.2.2
    · exact hhist s ⟨hs, h⟩
  refine MathlibExt.Analysis.ODE.ScalarDelayCharacteristic.eventually_le_of_delayed_logistic
    hp.u_nonneg hβ (by positivity) hx.continuous_I.continuousOn
    (fun t ht => hx.hasDerivWithinAt_I t ht) hI0
    (fun t ht => by linarith [hN t ht, (hnn t ht).1, (hnn t ht).2.1, (hnn t ht).2.2.1])
    (fun t ht => ?_) hδ
  obtain ⟨h1, h2, h3, -, h5⟩ := hnn t ht
  have hIu := hI0 (t - p.u) (by linarith)
  have hNt := hN t ht
  have e0 : p.β₀ * S₀ t * I (t - p.u) ≤ β * S₀ t * I (t - p.u) := by
    have := mul_nonneg h1 hIu; nlinarith
  have e1 : p.β₁ * S₁ t * I (t - p.u) ≤ β * S₁ t * I (t - p.u) := by
    have := mul_nonneg h2 hIu; nlinarith
  have e2 : p.β₂ * S₂ t * I (t - p.u) ≤ β * S₂ t * I (t - p.u) := by
    have := mul_nonneg h3 hIu; nlinarith
  have e3 : β * (S₀ t + S₁ t + S₂ t) * I (t - p.u) ≤ β * (p.B / p.μ - I t) * I (t - p.u) := by
    have : 0 ≤ β * I (t - p.u) := by positivity
    nlinarith
  nlinarith

private theorem tendsto_of_eventually_abs_le {f : ℝ → ℝ} {L : ℝ}
    (h : ∀ ε > 0, ∀ᶠ t in atTop, |f t - L| ≤ ε) : Tendsto f atTop (𝓝 L) :=
  Metric.tendsto_nhds.2 fun ε hε => (h (ε / 2) (half_pos hε)).mono fun t ht => by
    rw [Real.dist_eq]; linarith

private theorem eventually_shift {f : ℝ → ℝ} {u ε : ℝ} (h : ∀ᶠ t in atTop, f t ≤ ε) :
    ∀ᶠ t in atTop, f (t - u) ≤ ε := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 h
  exact eventually_atTop.2 ⟨T + u, fun t ht => hT _ (by linarith)⟩

/-- **Global attractivity of the disease-free equilibrium.** Let the parameters be admissible
(`Params.Admissible`) with `β₀, β₁, β₂ ≤ 𝒟₀` (`Params.D₀`), and let `(S₀, S₁, S₂, Z, I)` be a
solution (`Params.IsSolution`) whose components are nonnegative at every `t ≥ 0` and whose
initial state with history `I` lies in `𝒳_u` (`Params.InPhaseSet`). Then, as `t → ∞`,
`S₀(t) → B / μ` and `S₁(t), S₂(t), Z(t), I(t) → 0`: the solution converges to the disease-free
equilibrium `E⁰ = (B / μ, 0, 0, 0, 0)`.

Source: D. Denu, S. Ngoma and R. B. Salako, "Analysis of a time-delayed HIV/AIDS epidemic model with
education campaigns", arXiv:2101.05925v2 (2021), Section 1.2, Theorem 1.1 (second statement), and
its proof in Section 3 from Lemma 3.2. -/
theorem IsSolution.tendsto_diseaseFree (hp : p.Admissible) {S₀ S₁ S₂ Z I : ℝ → ℝ}
    (hx : p.IsSolution S₀ S₁ S₂ Z I)
    (hnn : ∀ t, 0 ≤ t → 0 ≤ S₀ t ∧ 0 ≤ S₁ t ∧ 0 ≤ S₂ t ∧ 0 ≤ Z t ∧ 0 ≤ I t)
    (h0 : p.InPhaseSet (S₀ 0) (S₁ 0) (S₂ 0) (Z 0) I)
    (hβ₀ : p.β₀ ≤ p.D₀) (hβ₁ : p.β₁ ≤ p.D₀) (hβ₂ : p.β₂ ≤ p.D₀) :
    Tendsto S₀ atTop (𝓝 (p.B / p.μ)) ∧ Tendsto S₁ atTop (𝓝 0) ∧ Tendsto S₂ atTop (𝓝 0) ∧
      Tendsto Z atTop (𝓝 0) ∧ Tendsto I atTop (𝓝 0) := by
  have hB := hp.B_pos; have hμ := hp.μ_pos; have hd := hp.d_pos; have hη := hp.η_pos
  have hq := hp.q_pos; have hg₁ := hp.γ₁_pos; have hg₂ := hp.γ₂_pos
  have hb₀ := hp.β₀_pos; have hb₁ := hp.β₁_pos; have hb₂ := hp.β₂_pos
  have hγ : 0 < p.γ := by have := hp.γ₀_pos; unfold γ; positivity
  have hD : 0 < p.D₀ := by unfold D₀; positivity
  have hBD : p.B / p.μ - (p.μ + p.d) / p.D₀ = 0 := by unfold D₀; field_simp; ring
  have hN : ∀ t, 0 ≤ t → S₀ t + S₁ t + S₂ t + I t ≤ p.B / p.μ := fun t ht => by
    simpa using (hx.inPhaseSet hp hnn h0 ht).2.2.2.2.2.1
  have hnnev : ∀ᶠ t in atTop, 0 ≤ S₀ t ∧ 0 ≤ S₁ t ∧ 0 ≤ S₂ t ∧ 0 ≤ Z t ∧ 0 ≤ I t ∧
      S₀ t + S₁ t + S₂ t + I t ≤ p.B / p.μ :=
    eventually_atTop.2 ⟨0, fun t ht => ⟨(hnn t ht).1, (hnn t ht).2.1, (hnn t ht).2.2.1,
      (hnn t ht).2.2.2.1, (hnn t ht).2.2.2.2, hN t ht⟩⟩
  have hnnu : ∀ᶠ t in atTop, 0 ≤ I (t - p.u) :=
    eventually_atTop.2 ⟨p.u, fun t ht => (hnn (t - p.u) (by linarith)).2.2.2.2⟩
  -- the infected class
  have hIev : ∀ ε > 0, ∀ᶠ t in atTop, I t ≤ ε := fun ε hε => by
    have := hx.eventually_I_le hp hnn h0 hD hβ₀ hβ₁ hβ₂ hε
    rwa [hBD, max_self, zero_add] at this
  have hI : Tendsto I atTop (𝓝 0) := tendsto_of_eventually_abs_le fun ε hε => by
    filter_upwards [hIev ε hε, hnnev] with t h1 h2
    rw [sub_zero, abs_of_nonneg h2.2.2.2.2.1]; exact h1
  -- the campaign information
  have hZev : ∀ ε > 0, ∀ᶠ t in atTop, Z t ≤ ε := fun ε hε => by
    have := MathlibExt.Analysis.ODE.ScalarDelayCharacteristic.eventually_le_of_hasDerivWithinAt_le
      (t₀ := 0) (g := fun t => p.q * I t) (G := 0) hη hx.continuous_Z.continuousOn
      (fun t ht => hx.hasDerivWithinAt_Z t ht)
      (fun ε hε => by
        filter_upwards [hIev (ε / p.q) (by positivity)] with t ht
        have := mul_le_mul_of_nonneg_left ht hq.le
        rw [mul_div_cancel₀ _ hq.ne'] at this
        linarith) (fun t _ => le_rfl) hε
    simpa using this
  have hZ : Tendsto Z atTop (𝓝 0) := tendsto_of_eventually_abs_le fun ε hε => by
    filter_upwards [hZev ε hε, hnnev] with t h1 h2
    rw [sub_zero, abs_of_nonneg h2.2.2.2.1]; exact h1
  -- the protected susceptibles
  have hS₁ : Tendsto S₁ atTop (𝓝 0) := by
    have hev : ∀ ε > 0, ∀ᶠ t in atTop, S₁ t ≤ ε := fun ε hε => by
      have := MathlibExt.Analysis.ODE.ScalarDelayCharacteristic.eventually_le_of_hasDerivWithinAt_le
        (t₀ := 0) (g := fun t => p.γ₁ * S₀ t * Z t - p.β₁ * S₁ t * I (t - p.u)) (G := 0) hμ
        hx.continuous_S₁.continuousOn (fun t ht => hx.hasDerivWithinAt_S₁ t ht)
        (fun ε hε => by
          filter_upwards [hZev (ε / (p.γ₁ * (p.B / p.μ))) (by positivity), hnnev, hnnu]
            with t hZt h2 hIu
          obtain ⟨h0', h1', h2', hZ', h4', hNt⟩ := h2
          have hS₀t : S₀ t ≤ p.B / p.μ := by linarith
          have k1 : p.γ₁ * S₀ t * Z t ≤ p.γ₁ * (p.B / p.μ) * Z t := by
            have := mul_le_mul_of_nonneg_right hS₀t hZ'; nlinarith
          have k2 : p.γ₁ * (p.B / p.μ) * Z t ≤ ε := by
            have := mul_le_mul_of_nonneg_left hZt (by positivity : (0 : ℝ) ≤ p.γ₁ * (p.B / p.μ))
            rwa [mul_div_cancel₀ _ (by positivity)] at this
          have k3 : 0 ≤ p.β₁ * S₁ t * I (t - p.u) := by positivity
          linarith) (fun t _ => le_rfl) hε
      simpa using this
    exact tendsto_of_eventually_abs_le fun ε hε => by
      filter_upwards [hev ε hε, hnnev] with t h1 h2
      rw [sub_zero, abs_of_nonneg h2.2.1]; exact h1
  have hS₂ : Tendsto S₂ atTop (𝓝 0) := by
    have hev : ∀ ε > 0, ∀ᶠ t in atTop, S₂ t ≤ ε := fun ε hε => by
      have := MathlibExt.Analysis.ODE.ScalarDelayCharacteristic.eventually_le_of_hasDerivWithinAt_le
        (t₀ := 0) (g := fun t => p.γ₂ * S₀ t * Z t - p.β₂ * S₂ t * I (t - p.u)) (G := 0) hμ
        hx.continuous_S₂.continuousOn (fun t ht => hx.hasDerivWithinAt_S₂ t ht)
        (fun ε hε => by
          filter_upwards [hZev (ε / (p.γ₂ * (p.B / p.μ))) (by positivity), hnnev, hnnu]
            with t hZt h2 hIu
          obtain ⟨h0', h1', h2', hZ', h4', hNt⟩ := h2
          have hS₀t : S₀ t ≤ p.B / p.μ := by linarith
          have k1 : p.γ₂ * S₀ t * Z t ≤ p.γ₂ * (p.B / p.μ) * Z t := by
            have := mul_le_mul_of_nonneg_right hS₀t hZ'; nlinarith
          have k2 : p.γ₂ * (p.B / p.μ) * Z t ≤ ε := by
            have := mul_le_mul_of_nonneg_left hZt (by positivity : (0 : ℝ) ≤ p.γ₂ * (p.B / p.μ))
            rwa [mul_div_cancel₀ _ (by positivity)] at this
          have k3 : 0 ≤ p.β₂ * S₂ t * I (t - p.u) := by positivity
          linarith) (fun t _ => le_rfl) hε
      simpa using this
    exact tendsto_of_eventually_abs_le fun ε hε => by
      filter_upwards [hev ε hε, hnnev] with t h1 h2
      rw [sub_zero, abs_of_nonneg h2.2.2.1]; exact h1
  -- the general susceptibles
  have hS₀ : Tendsto S₀ atTop (𝓝 (p.B / p.μ)) := by
    have hev : ∀ ε > 0, ∀ᶠ t in atTop, p.B / p.μ - ε ≤ S₀ t := fun ε hε => by
      exact MathlibExt.Analysis.ODE.ScalarDelayCharacteristic.eventually_ge_of_hasDerivWithinAt_ge
        (t₀ := 0) (g := fun t => p.B - p.γ * S₀ t * Z t - p.β₀ * S₀ t * I (t - p.u)) (G := p.B) hμ
        hx.continuous_S₀.continuousOn (fun t ht => hx.hasDerivWithinAt_S₀ t ht)
        (fun ε hε => by
          have hc : 0 < p.B / p.μ := by positivity
          filter_upwards [hZev (ε / (2 * (p.γ * (p.B / p.μ)))) (by positivity),
            eventually_shift (u := p.u) (hIev (ε / (2 * (p.β₀ * (p.B / p.μ)))) (by positivity)),
            hnnev, hnnu] with t hZt hIt h2 hIu
          obtain ⟨h0', h1', h2', hZ', h4', hNt⟩ := h2
          have hS₀t : S₀ t ≤ p.B / p.μ := by linarith
          have k1 : p.γ * S₀ t * Z t ≤ ε / 2 := by
            have a1 : p.γ * S₀ t * Z t ≤ p.γ * (p.B / p.μ) * Z t := by
              have := mul_le_mul_of_nonneg_right hS₀t hZ'; nlinarith
            have a2 := mul_le_mul_of_nonneg_left hZt (by positivity : (0 : ℝ) ≤ p.γ * (p.B / p.μ))
            have a3 : p.γ * (p.B / p.μ) * (ε / (2 * (p.γ * (p.B / p.μ)))) = ε / 2 := by
              field_simp
            linarith
          have k2 : p.β₀ * S₀ t * I (t - p.u) ≤ ε / 2 := by
            have a1 : p.β₀ * S₀ t * I (t - p.u) ≤ p.β₀ * (p.B / p.μ) * I (t - p.u) := by
              have := mul_le_mul_of_nonneg_right hS₀t hIu; nlinarith
            have a2 := mul_le_mul_of_nonneg_left hIt (by positivity : (0 : ℝ) ≤ p.β₀ * (p.B / p.μ))
            have a3 : p.β₀ * (p.B / p.μ) * (ε / (2 * (p.β₀ * (p.B / p.μ)))) = ε / 2 := by
              field_simp
            linarith
          linarith) (fun t _ => le_rfl) hε
    exact tendsto_of_eventually_abs_le fun ε hε => by
      filter_upwards [hev ε hε, hnnev] with t h1 h2
      obtain ⟨-, h1', h2', -, h4', hNt⟩ := h2
      rw [abs_le]; constructor <;> linarith
  exact ⟨hS₀, hS₁, hS₂, hZ, hI⟩

/-- **Eventual upper bound on the infected class when `β₀ > 𝒟₀`.** Let the parameters be
admissible (`Params.Admissible`) with `β₁, β₂ ≤ β₀` and `β₀ > 𝒟₀` (`Params.D₀`), and let
`(S₀, S₁, S₂, Z, I)` be a solution (`Params.IsSolution`) whose components are nonnegative at
every `t ≥ 0` and whose initial state with history `I` lies in `𝒳_u` (`Params.InPhaseSet`).
Then for every `δ > 0`, eventually `I(t) ≤ (μ + d) (β₀ - 𝒟₀) / (𝒟₀ β₀) + δ`; that is,
`limsup I ≤ (μ + d) (β₀ - 𝒟₀) / (𝒟₀ β₀)`.

Source: D. Denu, S. Ngoma and R. B. Salako, "Analysis of a time-delayed HIV/AIDS epidemic model with
education campaigns", arXiv:2101.05925v2 (2021), Section 1.2, Theorem 1.6, upper bound in (1.19),
proved from Lemma 3.2. -/
theorem IsSolution.eventually_I_le_of_D₀_lt (hp : p.Admissible) {S₀ S₁ S₂ Z I : ℝ → ℝ}
    (hx : p.IsSolution S₀ S₁ S₂ Z I)
    (hnn : ∀ t, 0 ≤ t → 0 ≤ S₀ t ∧ 0 ≤ S₁ t ∧ 0 ≤ S₂ t ∧ 0 ≤ Z t ∧ 0 ≤ I t)
    (h0 : p.InPhaseSet (S₀ 0) (S₁ 0) (S₂ 0) (Z 0) I)
    (hβ₁ : p.β₁ ≤ p.β₀) (hβ₂ : p.β₂ ≤ p.β₀) (h : p.D₀ < p.β₀) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t in atTop, I t ≤ (p.μ + p.d) * (p.β₀ - p.D₀) / (p.D₀ * p.β₀) + δ := by
  have hB := hp.B_pos; have hμ := hp.μ_pos; have hd := hp.d_pos; have hb₀ := hp.β₀_pos
  have hD : 0 < p.D₀ := by unfold D₀; positivity
  have heq : p.B / p.μ - (p.μ + p.d) / p.β₀ = (p.μ + p.d) * (p.β₀ - p.D₀) / (p.D₀ * p.β₀) := by
    unfold D₀; field_simp
  have hpos : 0 < (p.μ + p.d) * (p.β₀ - p.D₀) / (p.D₀ * p.β₀) := by
    have : 0 < p.β₀ - p.D₀ := by linarith
    positivity
  have := hx.eventually_I_le hp hnn h0 hb₀ le_rfl hβ₁ hβ₂ hδ
  rwa [heq, max_eq_left hpos.le] at this

/-- **The eventual upper bound increases with the transmission rate.** For admissible parameters
(`Params.Admissible`) and `0 < b ≤ b'`,
`(μ + d) (b - 𝒟₀) / (𝒟₀ b) ≤ (μ + d) (b' - 𝒟₀) / (𝒟₀ b')` (`Params.D₀`). So the bound of
`Params.IsSolution.eventually_I_le_of_D₀_lt` does not increase when a longer delay lowers `β₀`.

Source: D. Denu, S. Ngoma and R. B. Salako, "Analysis of a time-delayed HIV/AIDS epidemic model with
education campaigns", arXiv:2101.05925v2 (2021), Section 1.2, the remark after Theorem 1.6. -/
theorem permanenceBound_le (hp : p.Admissible) {b b' : ℝ} (hb : 0 < b) (hbb : b ≤ b') :
    (p.μ + p.d) * (b - p.D₀) / (p.D₀ * b) ≤ (p.μ + p.d) * (b' - p.D₀) / (p.D₀ * b') := by
  have hB := hp.B_pos; have hμ := hp.μ_pos; have hd := hp.d_pos
  have hD : 0 < p.D₀ := by unfold D₀; positivity
  have hb' : 0 < b' := hb.trans_le hbb
  have e : ∀ c, 0 < c → (p.μ + p.d) * (c - p.D₀) / (p.D₀ * c) =
      (p.μ + p.d) / p.D₀ - (p.μ + p.d) / c := fun c hc => by field_simp
  rw [e b hb, e b' hb']
  have : (p.μ + p.d) / b' ≤ (p.μ + p.d) / b :=
    div_le_div_of_nonneg_left (by positivity) hb hbb
  linarith

end Params

end Domains.Biology.Epidemiology.DelayedHIVEducation
