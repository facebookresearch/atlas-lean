/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import MathlibExt.Analysis.ODE.LaSalle
import Mathlib.LinearAlgebra.Matrix.Block
import Domains.Biology.Dynamics.PlanarStability
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import MathlibExt.Analysis.ODE.MaximalSolution
import MathlibExt.Analysis.ODE.InvariantRegions
import MathlibExt.Analysis.ODE.ComparisonBounds
import MathlibExt.Analysis.ODE.LinearizedStabilityExistence
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Threshold dynamics of the SEIAQHR model with five interventions

The model of Abidemi, Zainuddin and Aziz (2021) divides a population into susceptible `S`,
self-quarantined susceptible `S_q`, exposed `E`, symptomatic infectious `I`, asymptomatic
infectious `A`, quarantined infected `Q`, hospitalized `H` and recovered `R` individuals, under
five constant controls: personal protection `φ₁`, contact tracing and testing of exposed
individuals `φ₂`, treatment of timely diagnosed (asymptomatic) `φ₃`, delayed diagnosed
(symptomatic) `φ₄` and hospitalized `φ₅` individuals. With force of infection
`λ = (1 - φ₁) β (I + η A + ρ H)` and `θ₃ = 1 - θ₁ - θ₂`, the model (their Eqs. (2a)–(2h)) is

  `S' = Λ - λ S - (ω + μ) S + ε S_q`,   `S_q' = ω S - (ε + μ) S_q`,
  `E' = λ S - (σ + μ + φ₂) E`,   `I' = θ₁ σ E - (αᵢ + γᵢ + d + μ + φ₄) I`,
  `A' = θ₂ σ E - (γₐ + μ + φ₃) A`,   `Q' = (θ₃ σ + φ₂) E - (α_q + γ_q + μ) Q`,
  `H' = (αᵢ + φ₄) I + φ₃ A + α_q Q - (γ_h + d + μ + φ₅) H`,
  `R' = (γ_h + φ₅) H + γ_q Q + γᵢ I + γₐ A - μ R`.

## Conventions

A state `x : Fin 5 ⊕ Fin 3 → ℝ` lists the infected compartments `(E, I, A, Q, H)` first, as
`x (inl 0), …, x (inl 4)`, then `(S, S_q, R)` as `x (inr 0), x (inr 1), x (inr 2)`, so that the
Jacobian at the disease-free equilibrium is block lower triangular, as in van den Driessche and
Watmough (2002). States carry the sup norm. A solution is defined on `[0, ∞)` with two-sided
derivatives (`IsSolution`), as in `MathlibExt.Biology.Epidemiology.NextGenerationMatrix`. The
outflow rates are `g₁ = σ + μ + φ₂`, `g₂ = αᵢ + γᵢ + d + μ + φ₄`, `g₃ = γₐ + μ + φ₃`,
`g₄ = α_q + γ_q + μ`, `g₆ = γ_h + d + μ + φ₅`, and `g₅ = αᵢ + φ₄`. The parameters are real
numbers (`Parameters`); `Parameters.IsAdmissible` collects the sign conditions.

## Main definitions

* `Parameters`, `Parameters.IsAdmissible`: the parameters and their admissible range.
* `field`, `IsSolution`: the vector field and its solutions on `[0, ∞)`.
* `dfe`: the disease-free state `(0, 0, 0, 0, 0, S*, S_q*, 0)`, with
  `S* = Λ (ε + μ) / (μ (ε + ω + μ))` and `S_q* = Λ ω / (μ (ε + ω + μ))`.
* `Rc`: the formula for the control reproduction number.
* `feasibleRegion`: the nonnegative states with total population at most `Λ / μ`.

## Main result

* `control_reproduction_number`: for admissible parameters, the disease-free state is an
  equilibrium; the next-generation matrices `F` and `V` are the Jacobians of the new-infection
  and transfer rates; `R_c` is the spectral radius of `F V⁻¹`, which vanishes outside its first
  row; the linearization at the disease-free equilibrium is
  Hurwitz iff `R_c < 1`; for `R_c < 1` the equilibrium is locally exponentially stable: every
  state near it starts a solution, and every such solution decays to it exponentially; the
  equilibrium is unstable in the feasible region for `R_c > 1`, and
  globally asymptotically stable in the feasible region for `R_c ≤ 1`; solutions starting in
  the feasible region exist and stay in it; and with no controls `R_c` is the basic
  reproduction number `R₀`, the sum of the symptomatic, asymptomatic and hospitalized
  contributions.

## Proof outline

* Only the first row of `F` can be nonzero, so `F V⁻¹` vanishes outside its first row, its
  eigenvalues are its `(0, 0)` entry and `0`, and its spectral radius is that entry, computed
  from the first column of `V⁻¹` (`newInfectionMatrix_mul_inv`, `R0_eq_Rc`).
* The Hurwitz criterion and the spectral instability come from the threshold theorems of
  `NextGenerationMatrix`, the uninfected block being Hurwitz for `μ > 0` and `ω, ε ≥ 0`
  (`uninfectedBlock_isHurwitz`). Local exponential stability for `R_c < 1`, existence of
  solutions included, follows by Lyapunov's indirect method for the smooth field
  (`MathlibExt.Analysis.ODE.LinearizedStability.exists_solution_and_decay_of_contDiffAt`).
* On the feasible region `S + S_q ≤ S* + S_q*`, so `S - S* ≤ |S(0) - S*| e^{-(ω + ε + μ) t}`
  along solutions in it (`susceptible_sub_le`, by
  `MathlibExt.Analysis.ODE.ComparisonBounds.le_of_decay`). The source's Lyapunov function
  `L = a₁ E + a₂ I + a₃ A + a₄ Q + a₅ H` has rate
  `g₁ g₆ (R_c - 1) E + g₆ (1 - φ₁) β (S - S*) (I + η A + ρ H)` (`lyapunov_rate`). For `R_c ≤ 1`
  this bounds the growth of `L` along solutions, and linear relaxation then bounds every
  compartment, which gives stability (`exists_norm_sub_dfe_le`). The ω-limit set of a solution
  is invariant (`MathlibExt.Analysis.ODE.isInvariant_setOf_mapClusterPt`), has `S ≤ S*`, and
  carries a constant value of `L`; an entire solution with these properties is the
  equilibrium, which gives attraction (`tendsto_dfe`).
* For `R_c > 1` a positive growth rate `s` and weights `w ≥ 0` with `w_E = 1` make
  `W = w · (E, I, A, Q, H)` grow like `e^{s t / 2}` near the equilibrium, while `W` is bounded on
  the feasible region (`unstable_of_one_lt_Rc`).

## References

* A. Abidemi, Z. M. Zainuddin and N. A. B. Aziz, *Impact of control interventions on COVID-19
  population dynamics in Malaysia: a mathematical study*, Eur. Phys. J. Plus 136 (2021) 237,
  Definition 1 (Eqs. (5a)–(5h)), Eq. (6), Theorem 1 (Eqs. (7)–(8)), Lemma 3, Remark 1
  (Eqs. (10)–(11)) and Theorem 3. <https://doi.org/10.1140/epjp/s13360-021-01205-5>
* P. van den Driessche and J. Watmough, *Reproduction numbers and sub-threshold endemic
  equilibria for compartmental models of disease transmission*, Math. Biosci. 180 (2002)
  29–48, Theorem 2.
-/

@[expose] public section

open Matrix Filter Set
open scoped Topology
open MathlibExt.Biology.Epidemiology

namespace Domains.Biology.Epidemiology.SEIAQHRInterventions

/-- **Parameters of the SEIAQHR model with five interventions**, as real numbers with no sign
assumptions (`Parameters.IsAdmissible` gives the model's). -/
structure Parameters where
  /-- Recruitment rate `Λ` of susceptible individuals. -/
  Λ : ℝ
  /-- Transmission rate `β`. -/
  β : ℝ
  /-- Relative infectiousness `η` of asymptomatic individuals. -/
  η : ℝ
  /-- Relative infectiousness `ρ` of hospitalized individuals. -/
  ρ : ℝ
  /-- Rate `ω` at which susceptible individuals move to self-quarantine. -/
  ω : ℝ
  /-- Rate `ε` at which self-quarantined individuals become susceptible again. -/
  ε : ℝ
  /-- Natural death rate `μ`. -/
  μ : ℝ
  /-- Rate `σ` at which exposed individuals progress to the infected classes `I`, `A`, `Q`. -/
  σ : ℝ
  /-- Fraction `θ₁` of exposed individuals that become symptomatic. -/
  θ₁ : ℝ
  /-- Fraction `θ₂` of exposed individuals that become asymptomatic. -/
  θ₂ : ℝ
  /-- Hospitalization rate `αᵢ` of symptomatic individuals. -/
  αi : ℝ
  /-- Recovery rate `γᵢ` of symptomatic individuals. -/
  γi : ℝ
  /-- Recovery rate `γₐ` of asymptomatic individuals. -/
  γa : ℝ
  /-- Hospitalization rate `α_q` of quarantined infected individuals. -/
  αq : ℝ
  /-- Recovery rate `γ_q` of quarantined infected individuals. -/
  γq : ℝ
  /-- Recovery rate `γ_h` of hospitalized individuals. -/
  γh : ℝ
  /-- Disease-induced death rate `d`. -/
  d : ℝ
  /-- Personal protection `φ₁`. -/
  φ₁ : ℝ
  /-- Contact tracing and testing of exposed individuals `φ₂`. -/
  φ₂ : ℝ
  /-- Treatment of timely diagnosed (asymptomatic) individuals `φ₃`. -/
  φ₃ : ℝ
  /-- Treatment of delayed diagnosed (symptomatic) individuals `φ₄`. -/
  φ₄ : ℝ
  /-- Treatment of hospitalized individuals `φ₅`. -/
  φ₅ : ℝ

namespace Parameters

variable (p : Parameters)

-- The fraction `θ₃ = 1 - θ₁ - θ₂` of exposed individuals that are quarantined.
def θ₃ : ℝ := 1 - p.θ₁ - p.θ₂

-- The effective transmission rate `(1 - φ₁) β`.
def b : ℝ := (1 - p.φ₁) * p.β

-- The outflow rates `g₁, …, g₆` of the source.
def g₁ : ℝ := p.σ + p.μ + p.φ₂
def g₂ : ℝ := p.αi + p.γi + p.d + p.μ + p.φ₄
def g₃ : ℝ := p.γa + p.μ + p.φ₃
def g₄ : ℝ := p.αq + p.γq + p.μ
def g₅ : ℝ := p.αi + p.φ₄
def g₆ : ℝ := p.γh + p.d + p.μ + p.φ₅

-- The disease-free levels `S* = Λ (ε + μ) / (μ (ε + ω + μ))` and `S_q* = Λ ω / (μ (ε + ω + μ))`.
noncomputable def Sstar : ℝ := p.Λ * (p.ε + p.μ) / (p.μ * (p.ε + p.ω + p.μ))
noncomputable def Sqstar : ℝ := p.Λ * p.ω / (p.μ * (p.ε + p.ω + p.μ))

/-- **Admissible parameters of the SEIAQHR model with five interventions**: `Λ, β, σ, μ > 0`;
`ω, ε, αᵢ, γᵢ, γₐ, α_q, γ_q, γ_h, d ≥ 0`; `θ₁, θ₂ ≥ 0` with `θ₁ + θ₂ ≤ 1`; `0 ≤ η < 1` and
`0 ≤ ρ < 1`; and controls `φ₁, …, φ₅ ∈ [0, 1]`. -/
structure IsAdmissible : Prop where
  Λ_pos : 0 < p.Λ
  β_pos : 0 < p.β
  σ_pos : 0 < p.σ
  μ_pos : 0 < p.μ
  ω_nonneg : 0 ≤ p.ω
  ε_nonneg : 0 ≤ p.ε
  αi_nonneg : 0 ≤ p.αi
  γi_nonneg : 0 ≤ p.γi
  γa_nonneg : 0 ≤ p.γa
  αq_nonneg : 0 ≤ p.αq
  γq_nonneg : 0 ≤ p.γq
  γh_nonneg : 0 ≤ p.γh
  d_nonneg : 0 ≤ p.d
  θ₁_nonneg : 0 ≤ p.θ₁
  θ₂_nonneg : 0 ≤ p.θ₂
  θ_sum_le : p.θ₁ + p.θ₂ ≤ 1
  η_nonneg : 0 ≤ p.η
  η_lt_one : p.η < 1
  ρ_nonneg : 0 ≤ p.ρ
  ρ_lt_one : p.ρ < 1
  φ₁_mem : p.φ₁ ∈ Icc (0 : ℝ) 1
  φ₂_mem : p.φ₂ ∈ Icc (0 : ℝ) 1
  φ₃_mem : p.φ₃ ∈ Icc (0 : ℝ) 1
  φ₄_mem : p.φ₄ ∈ Icc (0 : ℝ) 1
  φ₅_mem : p.φ₅ ∈ Icc (0 : ℝ) 1

end Parameters

/-- **Formula for the control reproduction number of the SEIAQHR model with five
interventions** (the source's Theorem 1, Eq. (7)): with `g₁ = σ + μ + φ₂`,
`g₂ = αᵢ + γᵢ + d + μ + φ₄`, `g₃ = γₐ + μ + φ₃`, `g₄ = α_q + γ_q + μ`, `g₅ = αᵢ + φ₄`,
`g₆ = γ_h + d + μ + φ₅`, `θ₃ = 1 - θ₁ - θ₂` and `S* = Λ (ε + μ) / (μ (ε + ω + μ))`,
`R_c = (1 - φ₁) β S* / (g₁ g₂ g₃ g₄ g₆) · (g₃ g₄ g₆ θ₁ σ + g₃ g₄ g₅ ρ θ₁ σ + g₂ g₄ g₆ η θ₂ σ
+ g₂ g₄ ρ θ₂ σ φ₃ + g₂ g₃ ρ α_q (θ₃ σ + φ₂))`. The statement of the source's Theorem 1 prints
`g₆` as `γ_h + d μ + φ₅`; its proof, like the model, has `γ_h + d + μ + φ₅`. -/
noncomputable def Rc (p : Parameters) : ℝ :=
  p.b * p.Sstar / (p.g₁ * p.g₂ * p.g₃ * p.g₄ * p.g₆) *
    (p.g₃ * p.g₄ * p.g₆ * p.θ₁ * p.σ + p.g₃ * p.g₄ * p.g₅ * p.ρ * p.θ₁ * p.σ +
      p.g₂ * p.g₄ * p.g₆ * p.η * p.θ₂ * p.σ + p.g₂ * p.g₄ * p.ρ * p.θ₂ * p.σ * p.φ₃ +
      p.g₂ * p.g₃ * p.ρ * p.αq * (p.θ₃ * p.σ + p.φ₂))

-- The force of infection `λ = (1 - φ₁) β (I + η A + ρ H)` at the state `x`.
def forceOfInfection (p : Parameters) (x : Fin 5 ⊕ Fin 3 → ℝ) : ℝ :=
  p.b * (x (.inl 1) + p.η * x (.inl 2) + p.ρ * x (.inl 4))

/-- **The SEIAQHR model with five interventions** (the source's model (2), Eqs. (2a)–(2h)). A
state `x : Fin 5 ⊕ Fin 3 → ℝ` lists the infected compartments first, `x (inl 0) = E`,
`x (inl 1) = I`, `x (inl 2) = A`, `x (inl 3) = Q`, `x (inl 4) = H`, then `x (inr 0) = S`,
`x (inr 1) = S_q`, `x (inr 2) = R`. With `λ = (1 - φ₁) β (I + η A + ρ H)` and
`θ₃ = 1 - θ₁ - θ₂`, the field is
`E' = λ S - (σ + μ + φ₂) E`, `I' = θ₁ σ E - (αᵢ + γᵢ + d + μ + φ₄) I`,
`A' = θ₂ σ E - (γₐ + μ + φ₃) A`, `Q' = (θ₃ σ + φ₂) E - (α_q + γ_q + μ) Q`,
`H' = (αᵢ + φ₄) I + φ₃ A + α_q Q - (γ_h + d + μ + φ₅) H`,
`S' = Λ - λ S - (ω + μ) S + ε S_q`, `S_q' = ω S - (ε + μ) S_q`,
`R' = (γ_h + φ₅) H + γ_q Q + γᵢ I + γₐ A - μ R`. -/
def field (p : Parameters) (x : Fin 5 ⊕ Fin 3 → ℝ) : Fin 5 ⊕ Fin 3 → ℝ :=
  Sum.elim
    ![forceOfInfection p x * x (.inr 0) - p.g₁ * x (.inl 0),
      p.θ₁ * p.σ * x (.inl 0) - p.g₂ * x (.inl 1),
      p.θ₂ * p.σ * x (.inl 0) - p.g₃ * x (.inl 2),
      (p.θ₃ * p.σ + p.φ₂) * x (.inl 0) - p.g₄ * x (.inl 3),
      p.g₅ * x (.inl 1) + p.φ₃ * x (.inl 2) + p.αq * x (.inl 3) - p.g₆ * x (.inl 4)]
    ![p.Λ - forceOfInfection p x * x (.inr 0) - (p.ω + p.μ) * x (.inr 0) + p.ε * x (.inr 1),
      p.ω * x (.inr 0) - (p.ε + p.μ) * x (.inr 1),
      (p.γh + p.φ₅) * x (.inl 4) + p.γq * x (.inl 3) + p.γi * x (.inl 1) + p.γa * x (.inl 2) -
        p.μ * x (.inr 2)]

section Components

variable (p : Parameters) (x : Fin 5 ⊕ Fin 3 → ℝ)

-- The eight components of the field.
@[simp] theorem field_inl_zero :
    field p x (.inl 0) = forceOfInfection p x * x (.inr 0) - p.g₁ * x (.inl 0) := rfl
@[simp] theorem field_inl_one :
    field p x (.inl 1) = p.θ₁ * p.σ * x (.inl 0) - p.g₂ * x (.inl 1) := rfl
@[simp] theorem field_inl_two :
    field p x (.inl 2) = p.θ₂ * p.σ * x (.inl 0) - p.g₃ * x (.inl 2) := rfl
@[simp] theorem field_inl_three :
    field p x (.inl 3) = (p.θ₃ * p.σ + p.φ₂) * x (.inl 0) - p.g₄ * x (.inl 3) := rfl
@[simp] theorem field_inl_four :
    field p x (.inl 4) =
      p.g₅ * x (.inl 1) + p.φ₃ * x (.inl 2) + p.αq * x (.inl 3) - p.g₆ * x (.inl 4) := rfl
@[simp] theorem field_inr_zero :
    field p x (.inr 0) = p.Λ - forceOfInfection p x * x (.inr 0) - (p.ω + p.μ) * x (.inr 0) +
      p.ε * x (.inr 1) := rfl
@[simp] theorem field_inr_one :
    field p x (.inr 1) = p.ω * x (.inr 0) - (p.ε + p.μ) * x (.inr 1) := rfl
@[simp] theorem field_inr_two :
    field p x (.inr 2) = (p.γh + p.φ₅) * x (.inl 4) + p.γq * x (.inl 3) + p.γi * x (.inl 1) +
      p.γa * x (.inl 2) - p.μ * x (.inr 2) := rfl

end Components

/-- **Disease-free equilibrium of the SEIAQHR model with five interventions** (the source's
Eq. (6)): the state with no infected or recovered individuals, `S = S* = Λ (ε + μ) /
(μ (ε + ω + μ))` and `S_q = S_q* = Λ ω / (μ (ε + ω + μ))`, in the coordinates of `field`. For
`μ ≠ 0` and `ε + ω + μ ≠ 0`, `field_dfe` proves that it is an equilibrium of `field`. -/
noncomputable def dfe (p : Parameters) : Fin 5 ⊕ Fin 3 → ℝ :=
  Sum.elim 0 ![p.Sstar, p.Sqstar, 0]

-- The new-infection rates `ℱ = (λ S, 0, 0, 0, 0)` of the infected compartments `(E, I, A, Q, H)`.
def newInfections (p : Parameters) (x : Fin 5 ⊕ Fin 3 → ℝ) : Fin 5 → ℝ :=
  ![forceOfInfection p x * x (.inr 0), 0, 0, 0, 0]

-- The other transfer rates `𝒱` of the infected compartments, so that their rates are `ℱ - 𝒱`.
def transfers (p : Parameters) (x : Fin 5 ⊕ Fin 3 → ℝ) : Fin 5 → ℝ :=
  ![p.g₁ * x (.inl 0), p.g₂ * x (.inl 1) - p.θ₁ * p.σ * x (.inl 0),
    p.g₃ * x (.inl 2) - p.θ₂ * p.σ * x (.inl 0),
    p.g₄ * x (.inl 3) - (p.θ₃ * p.σ + p.φ₂) * x (.inl 0),
    p.g₆ * x (.inl 4) - p.g₅ * x (.inl 1) - p.φ₃ * x (.inl 2) - p.αq * x (.inl 3)]

-- The new-infection matrix `F`, the Jacobian of `ℱ` in `(E, I, A, Q, H)` at the disease-free
-- equilibrium (`hasFDerivAt_newInfections`).
noncomputable def newInfectionMatrix (p : Parameters) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![0, p.b * p.Sstar, p.b * p.η * p.Sstar, 0, p.b * p.ρ * p.Sstar;
    0, 0, 0, 0, 0;
    0, 0, 0, 0, 0;
    0, 0, 0, 0, 0;
    0, 0, 0, 0, 0]

-- The transfer matrix `V`, the Jacobian of `𝒱` in `(E, I, A, Q, H)` (`hasFDerivAt_transfers`).
def transferMatrix (p : Parameters) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![p.g₁, 0, 0, 0, 0;
    -(p.θ₁ * p.σ), p.g₂, 0, 0, 0;
    -(p.θ₂ * p.σ), 0, p.g₃, 0, 0;
    -(p.θ₃ * p.σ + p.φ₂), 0, 0, p.g₄, 0;
    0, -p.g₅, -p.φ₃, -p.αq, p.g₆]

-- The infected components of the field are `ℱ - 𝒱`.
theorem field_inl (p : Parameters) (x : Fin 5 ⊕ Fin 3 → ℝ) (i : Fin 5) :
    field p x (.inl i) = newInfections p x i - transfers p x i := by
  fin_cases i <;> simp [field, newInfections, transfers]
  ring

-- `F` is the Jacobian of `ℱ` in the infected coordinates at the disease-free equilibrium.
theorem hasFDerivAt_newInfections (p : Parameters) :
    HasFDerivAt (fun y : Fin 5 → ℝ => newInfections p (Sum.elim y ![p.Sstar, p.Sqstar, 0]))
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (newInfectionMatrix p))) 0 := by
  have : (fun y : Fin 5 → ℝ => newInfections p (Sum.elim y ![p.Sstar, p.Sqstar, 0])) =
      ⇑(LinearMap.toContinuousLinearMap (Matrix.toLin' (newInfectionMatrix p))) := by
    funext y i
    fin_cases i <;>
      simp [newInfections, newInfectionMatrix, forceOfInfection, Matrix.mulVec, dotProduct,
        Fin.sum_univ_five]
    ring
  rw [this]
  exact ContinuousLinearMap.hasFDerivAt _

-- `V` is the Jacobian of `𝒱` in the infected coordinates (at any uninfected levels).
theorem hasFDerivAt_transfers (p : Parameters) (z : Fin 3 → ℝ) :
    HasFDerivAt (fun y : Fin 5 → ℝ => transfers p (Sum.elim y z))
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (transferMatrix p))) 0 := by
  have : (fun y : Fin 5 → ℝ => transfers p (Sum.elim y z)) =
      ⇑(LinearMap.toContinuousLinearMap (Matrix.toLin' (transferMatrix p))) := by
    funext y i
    fin_cases i <;>
      simp [transfers, transferMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_five] <;> ring
  rw [this]
  exact ContinuousLinearMap.hasFDerivAt _

/-! ### Signs under admissibility -/

namespace Parameters.IsAdmissible

variable {p : Parameters} (hp : p.IsAdmissible)
include hp

-- Signs of the derived quantities for admissible parameters.
theorem θ₃_nonneg : 0 ≤ p.θ₃ := by unfold Parameters.θ₃; linarith [hp.θ_sum_le]
theorem b_nonneg : 0 ≤ p.b := mul_nonneg (by linarith [hp.φ₁_mem.2]) hp.β_pos.le
theorem g₁_pos : 0 < p.g₁ := by
  unfold Parameters.g₁; linarith [hp.σ_pos, hp.μ_pos, hp.φ₂_mem.1]
theorem g₂_pos : 0 < p.g₂ := by
  unfold Parameters.g₂; linarith [hp.αi_nonneg, hp.γi_nonneg, hp.d_nonneg, hp.μ_pos, hp.φ₄_mem.1]
theorem g₃_pos : 0 < p.g₃ := by
  unfold Parameters.g₃; linarith [hp.γa_nonneg, hp.μ_pos, hp.φ₃_mem.1]
theorem g₄_pos : 0 < p.g₄ := by
  unfold Parameters.g₄; linarith [hp.αq_nonneg, hp.γq_nonneg, hp.μ_pos]
theorem g₅_nonneg : 0 ≤ p.g₅ := by
  unfold Parameters.g₅; linarith [hp.αi_nonneg, hp.φ₄_mem.1]
theorem g₆_pos : 0 < p.g₆ := by
  unfold Parameters.g₆; linarith [hp.γh_nonneg, hp.d_nonneg, hp.μ_pos, hp.φ₅_mem.1]
theorem den_pos : 0 < p.μ * (p.ε + p.ω + p.μ) :=
  mul_pos hp.μ_pos (by linarith [hp.ε_nonneg, hp.ω_nonneg, hp.μ_pos])
theorem Sstar_pos : 0 < p.Sstar :=
  div_pos (mul_pos hp.Λ_pos (by linarith [hp.ε_nonneg, hp.μ_pos])) hp.den_pos
theorem Sqstar_nonneg : 0 ≤ p.Sqstar :=
  div_nonneg (mul_nonneg hp.Λ_pos.le hp.ω_nonneg) hp.den_pos.le

-- `R_c ≥ 0` for admissible parameters.
theorem Rc_nonneg : 0 ≤ Rc p := by
  have := hp.θ₃_nonneg; have := hp.b_nonneg; have := hp.g₁_pos; have := hp.g₂_pos
  have := hp.g₃_pos; have := hp.g₄_pos; have := hp.g₅_nonneg; have := hp.g₆_pos
  have := hp.Sstar_pos; have := hp.σ_pos; have := hp.θ₁_nonneg; have := hp.θ₂_nonneg
  have := hp.η_nonneg; have := hp.ρ_nonneg; have := hp.αq_nonneg; have := hp.φ₂_mem.1
  have := hp.φ₃_mem.1
  unfold Rc
  positivity

end Parameters.IsAdmissible

/-! ### The next-generation matrix -/

-- The complex eigenvalues of a lower-triangular real matrix are its diagonal entries.
private theorem mem_spectrum_of_isLowerTriangular {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsLowerTriangular) {μ : ℂ} :
    μ ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)) ↔ ∃ i, μ = M i i := by
  have hT : (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) μ -
      M.map (algebraMap ℝ ℂ)).IsLowerTriangular := by
    intro i j hij
    have hne : i ≠ j := fun h => by subst h; exact lt_irrefl _ hij
    simp [Matrix.algebraMap_matrix_apply, hne, hM hij]
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    Matrix.det_of_isLowerTriangular _ hT, Finset.prod_eq_zero_iff]
  simp [Matrix.algebraMap_matrix_apply, sub_eq_zero]

-- The complex eigenvalues of a real matrix with at least two rows, whose rows other than the
-- first vanish, are its `(0, 0)` entry and `0`.
private theorem mem_spectrum_of_rows_zero {n : ℕ} {M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ}
    (hM : ∀ i j, i ≠ 0 → M i j = 0) {μ : ℂ} :
    μ ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)) ↔ μ = M 0 0 ∨ μ = 0 := by
  have hT : (algebraMap ℂ (Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ) μ -
      M.map (algebraMap ℝ ℂ)).IsUpperTriangular := by
    intro i j hij
    have hne : i ≠ j := fun h => by subst h; exact lt_irrefl _ hij
    have hi : i ≠ 0 := fun h => by subst h; exact (Fin.not_lt_zero _) hij
    simp [Matrix.algebraMap_matrix_apply, hne, hM i j hi]
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    Matrix.det_of_isUpperTriangular hT, Fin.prod_univ_succ]
  have hrest : ∀ i : Fin (n + 1), (algebraMap ℂ (Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ) μ -
      M.map (algebraMap ℝ ℂ)) i.succ i.succ = μ := by
    intro i
    simp [Matrix.algebraMap_matrix_apply, hM i.succ i.succ (Fin.succ_ne_zero i)]
  simp only [hrest, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_eq_zero,
    pow_eq_zero_iff (Nat.succ_ne_zero n)]
  simp [Matrix.algebraMap_matrix_apply, sub_eq_zero]

-- `V` is lower triangular.
theorem transferMatrix_isLowerTriangular (p : Parameters) :
    (transferMatrix p).IsLowerTriangular := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert hij; decide)

-- `F` is entrywise nonnegative.
theorem newInfectionMatrix_nonneg {p : Parameters} (hp : p.IsAdmissible) (i j : Fin 5) :
    0 ≤ newInfectionMatrix p i j := by
  have hb := hp.b_nonneg; have hS := hp.Sstar_pos.le
  have h1 := mul_nonneg hb hS
  have h2 := mul_nonneg (mul_nonneg hb hp.η_nonneg) hS
  have h3 := mul_nonneg (mul_nonneg hb hp.ρ_nonneg) hS
  fin_cases i <;> fin_cases j <;> simp [newInfectionMatrix, h1, h2, h3]

-- `V` is a nonsingular M-matrix.
theorem transferMatrix_isNonsingularMMatrix {p : Parameters} (hp : p.IsAdmissible) :
    (transferMatrix p).IsNonsingularMMatrix := by
  have := hp.θ₁_nonneg; have := hp.θ₂_nonneg; have := hp.θ₃_nonneg; have := hp.σ_pos
  have := hp.g₅_nonneg; have := hp.φ₃_mem.1; have := hp.αq_nonneg; have := hp.φ₂_mem.1
  refine ⟨fun i j hij => ?_, fun μ hμ => ?_⟩
  · have h1 := mul_nonneg hp.θ₁_nonneg hp.σ_pos.le
    have h2 := mul_nonneg hp.θ₂_nonneg hp.σ_pos.le
    have h3 := mul_nonneg hp.θ₃_nonneg hp.σ_pos.le
    fin_cases i <;> fin_cases j <;> simp [transferMatrix] at hij ⊢ <;> linarith
  · have hL : (-transferMatrix p).IsLowerTriangular := by
      intro i j hij
      simp [transferMatrix_isLowerTriangular p hij]
    obtain ⟨i, rfl⟩ := (mem_spectrum_of_isLowerTriangular hL).1 hμ
    have h1 := hp.g₁_pos; have h2 := hp.g₂_pos; have h3 := hp.g₃_pos; have h4 := hp.g₄_pos
    have h6 := hp.g₆_pos
    fin_cases i <;> simp [transferMatrix] <;> linarith

-- The first column of `V⁻¹`.
private noncomputable def firstColumn (p : Parameters) : Fin 5 → ℝ :=
  ![1 / p.g₁, p.θ₁ * p.σ / (p.g₁ * p.g₂), p.θ₂ * p.σ / (p.g₁ * p.g₃),
    (p.θ₃ * p.σ + p.φ₂) / (p.g₁ * p.g₄),
    (p.g₅ * (p.θ₁ * p.σ / (p.g₁ * p.g₂)) + p.φ₃ * (p.θ₂ * p.σ / (p.g₁ * p.g₃)) +
      p.αq * ((p.θ₃ * p.σ + p.φ₂) / (p.g₁ * p.g₄))) / p.g₆]

-- `V` maps the first column of `V⁻¹` to the first basis vector.
private theorem transferMatrix_mulVec_firstColumn {p : Parameters} (hp : p.IsAdmissible) :
    transferMatrix p *ᵥ firstColumn p = Pi.single 0 1 := by
  have h1 := hp.g₁_pos.ne'; have h2 := hp.g₂_pos.ne'; have h3 := hp.g₃_pos.ne'
  have h4 := hp.g₄_pos.ne'; have h6 := hp.g₆_pos.ne'
  funext i
  fin_cases i <;>
    simp [transferMatrix, firstColumn, Matrix.mulVec, dotProduct, Fin.sum_univ_five] <;>
      field_simp <;> ring

-- `F V⁻¹` vanishes outside its first row, and its `(0, 0)` entry is `R_c`.
theorem newInfectionMatrix_mul_inv {p : Parameters} (hp : p.IsAdmissible) :
    (∀ i j, i ≠ 0 → (newInfectionMatrix p * (transferMatrix p)⁻¹) i j = 0) ∧
      (newInfectionMatrix p * (transferMatrix p)⁻¹) 0 0 = Rc p := by
  have hdet : IsUnit (transferMatrix p).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (transferMatrix_isNonsingularMMatrix hp).isUnit
  have hcol : ∀ k, (transferMatrix p)⁻¹ k 0 = firstColumn p k := by
    intro k
    have h := congrFun (congrArg ((transferMatrix p)⁻¹ *ᵥ ·)
      (transferMatrix_mulVec_firstColumn hp)) k
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec,
      Matrix.mulVec_single_one] at h
    simpa using h.symm
  refine ⟨fun i j hi => ?_, ?_⟩
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    have : newInfectionMatrix p i k = 0 := by
      fin_cases i
      · exact absurd rfl hi
      all_goals fin_cases k <;> rfl
    rw [this, zero_mul]
  · rw [Matrix.mul_apply, Fin.sum_univ_five]
    simp only [hcol]
    have h1 := hp.g₁_pos.ne'; have h2 := hp.g₂_pos.ne'; have h3 := hp.g₃_pos.ne'
    have h4 := hp.g₄_pos.ne'; have h6 := hp.g₆_pos.ne'
    simp [newInfectionMatrix, firstColumn, Rc]
    field_simp
    ring

-- Theorem 1 of the source: `R_c` is the spectral radius of the next-generation matrix `F V⁻¹`.
theorem R0_eq_Rc {p : Parameters} (hp : p.IsAdmissible) :
    NextGenerationMatrix.R0 (newInfectionMatrix p) (transferMatrix p) = Rc p := by
  set K := newInfectionMatrix p * (transferMatrix p)⁻¹ with hKdef
  obtain ⟨hrows, hK00⟩ := newInfectionMatrix_mul_inv hp
  have hspec : spectrum ℂ (K.map (algebraMap ℝ ℂ)) = {((Rc p : ℝ) : ℂ), 0} := by
    ext μ
    rw [mem_spectrum_of_rows_zero (n := 3) hrows, hK00]
    simp
  rw [NextGenerationMatrix.R0, ← hKdef, spectralRadius, quasispectrum_eq_spectrum_union_zero,
    hspec, Set.union_singleton, Set.insert_eq_of_mem (by simp), iSup_insert, iSup_singleton]
  simp [abs_of_nonneg hp.Rc_nonneg]

/-! ### The basic reproduction number (the source's Remark 1) -/

namespace Parameters

-- The parameters with every control set to zero (the source's model (1)).
def withoutControls (p : Parameters) : Parameters :=
  ⟨p.Λ, p.β, p.η, p.ρ, p.ω, p.ε, p.μ, p.σ, p.θ₁, p.θ₂, p.αi, p.γi, p.γa, p.αq, p.γq, p.γh, p.d,
    0, 0, 0, 0, 0⟩

-- Setting the controls to zero keeps the parameters admissible.
theorem IsAdmissible.withoutControls {p : Parameters} (hp : p.IsAdmissible) :
    p.withoutControls.IsAdmissible where
  Λ_pos := hp.Λ_pos
  β_pos := hp.β_pos
  σ_pos := hp.σ_pos
  μ_pos := hp.μ_pos
  ω_nonneg := hp.ω_nonneg
  ε_nonneg := hp.ε_nonneg
  αi_nonneg := hp.αi_nonneg
  γi_nonneg := hp.γi_nonneg
  γa_nonneg := hp.γa_nonneg
  αq_nonneg := hp.αq_nonneg
  γq_nonneg := hp.γq_nonneg
  γh_nonneg := hp.γh_nonneg
  d_nonneg := hp.d_nonneg
  θ₁_nonneg := hp.θ₁_nonneg
  θ₂_nonneg := hp.θ₂_nonneg
  θ_sum_le := hp.θ_sum_le
  η_nonneg := hp.η_nonneg
  η_lt_one := hp.η_lt_one
  ρ_nonneg := hp.ρ_nonneg
  ρ_lt_one := hp.ρ_lt_one
  φ₁_mem := ⟨le_rfl, zero_le_one⟩
  φ₂_mem := ⟨le_rfl, zero_le_one⟩
  φ₃_mem := ⟨le_rfl, zero_le_one⟩
  φ₄_mem := ⟨le_rfl, zero_le_one⟩
  φ₅_mem := ⟨le_rfl, zero_le_one⟩

end Parameters

-- Eqs. (10) and (11) of the source: with no controls, `R_c` is
-- `β σ (ε + μ) (κ₂ κ₄ κ₅ η θ₂ + κ₃ κ₄ αᵢ ρ θ₁ + κ₂ κ₃ ρ θ₃ α_q + κ₃ κ₄ κ₅ θ₁) Λ /
-- (κ₁ κ₂ κ₃ κ₄ κ₅ μ (ε + ω + μ))` and splits as `R_{0I} + R_{0A} + R_{0H}`.
theorem Rc_withoutControls {p : Parameters} (hp : p.IsAdmissible) :
    Rc p.withoutControls =
      p.β * p.σ * (p.ε + p.μ) * ((p.αi + p.γi + p.d + p.μ) * (p.αq + p.γq + p.μ) *
          (p.γh + p.d + p.μ) * p.η * p.θ₂ +
        (p.γa + p.μ) * (p.αq + p.γq + p.μ) * p.αi * p.ρ * p.θ₁ +
        (p.αi + p.γi + p.d + p.μ) * (p.γa + p.μ) * p.ρ * p.θ₃ * p.αq +
        (p.γa + p.μ) * (p.αq + p.γq + p.μ) * (p.γh + p.d + p.μ) * p.θ₁) * p.Λ /
        ((p.σ + p.μ) * (p.αi + p.γi + p.d + p.μ) * (p.γa + p.μ) * (p.αq + p.γq + p.μ) *
          (p.γh + p.d + p.μ) * (p.μ * (p.ε + p.ω + p.μ))) ∧
    Rc p.withoutControls =
      p.β * p.σ * (p.ε + p.μ) * p.θ₁ * p.Λ /
          ((p.σ + p.μ) * (p.αi + p.γi + p.d + p.μ) * (p.μ * (p.ε + p.ω + p.μ))) +
        p.β * p.σ * (p.ε + p.μ) * p.η * p.θ₂ * p.Λ /
          ((p.σ + p.μ) * (p.γa + p.μ) * (p.μ * (p.ε + p.ω + p.μ))) +
        p.β * p.σ * (p.ε + p.μ) * p.ρ *
            ((p.αq + p.γq + p.μ) * p.αi * p.θ₁ + (p.αi + p.γi + p.d + p.μ) * p.αq * p.θ₃) * p.Λ /
          ((p.σ + p.μ) * (p.αi + p.γi + p.d + p.μ) * (p.αq + p.γq + p.μ) * (p.γh + p.d + p.μ) *
            (p.μ * (p.ε + p.ω + p.μ))) := by
  have h1 : p.σ + p.μ ≠ 0 := by linarith [hp.σ_pos, hp.μ_pos]
  have h2 : p.αi + p.γi + p.d + p.μ ≠ 0 := by
    linarith [hp.αi_nonneg, hp.γi_nonneg, hp.d_nonneg, hp.μ_pos]
  have h3 : p.γa + p.μ ≠ 0 := by linarith [hp.γa_nonneg, hp.μ_pos]
  have h4 : p.αq + p.γq + p.μ ≠ 0 := by linarith [hp.αq_nonneg, hp.γq_nonneg, hp.μ_pos]
  have h5 : p.γh + p.d + p.μ ≠ 0 := by linarith [hp.γh_nonneg, hp.d_nonneg, hp.μ_pos]
  have hμ : p.μ ≠ 0 := hp.μ_pos.ne'
  have hε : p.ε + p.ω + p.μ ≠ 0 := by linarith [hp.ε_nonneg, hp.ω_nonneg, hp.μ_pos]
  have hR : Rc p.withoutControls = p.β * (p.Λ * (p.ε + p.μ) / (p.μ * (p.ε + p.ω + p.μ))) /
      ((p.σ + p.μ) * (p.αi + p.γi + p.d + p.μ) * (p.γa + p.μ) * (p.αq + p.γq + p.μ) *
        (p.γh + p.d + p.μ)) *
      ((p.γa + p.μ) * (p.αq + p.γq + p.μ) * (p.γh + p.d + p.μ) * p.θ₁ * p.σ +
        (p.γa + p.μ) * (p.αq + p.γq + p.μ) * p.αi * p.ρ * p.θ₁ * p.σ +
        (p.αi + p.γi + p.d + p.μ) * (p.αq + p.γq + p.μ) * (p.γh + p.d + p.μ) * p.η * p.θ₂ * p.σ +
        (p.αi + p.γi + p.d + p.μ) * (p.γa + p.μ) * p.ρ * p.αq * (p.θ₃ * p.σ)) := by
    simp only [Rc, Parameters.withoutControls, Parameters.b, Parameters.Sstar, Parameters.θ₃,
      Parameters.g₁, Parameters.g₂, Parameters.g₃, Parameters.g₄, Parameters.g₅, Parameters.g₆]
    ring
  rw [hR]
  constructor
  · field_simp
    ring
  · field_simp
    ring

/-! ### The linearization at the disease-free equilibrium -/

-- The block of the Jacobian at the disease-free equilibrium that couples the infected
-- compartments `(E, I, A, Q, H)` to `(S, S_q, R)`.
noncomputable def crossBlock (p : Parameters) : Matrix (Fin 3) (Fin 5) ℝ :=
  !![0, -(p.b * p.Sstar), -(p.b * p.η * p.Sstar), 0, -(p.b * p.ρ * p.Sstar);
    0, 0, 0, 0, 0;
    0, p.γi, p.γa, p.γq, p.γh + p.φ₅]

-- The block of the Jacobian at the disease-free equilibrium of `(S, S_q, R)`.
def uninfectedBlock (p : Parameters) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-(p.ω + p.μ), p.ε, 0; p.ω, -(p.ε + p.μ), 0; 0, 0, -p.μ]

-- The Jacobian at the disease-free equilibrium, block lower triangular `[[F - V, 0], [C, D]]`
-- (`hasFDerivAt_field_dfe`).
noncomputable def jacobian (p : Parameters) : Matrix (Fin 5 ⊕ Fin 3) (Fin 5 ⊕ Fin 3) ℝ :=
  Matrix.fromBlocks (newInfectionMatrix p - transferMatrix p) 0 (crossBlock p)
    (uninfectedBlock p)

-- The disease-free levels satisfy `Λ = (ω + μ) S* - ε S_q*` and `S* + S_q* = Λ / μ`
-- (`μ ≠ 0`, `ε + ω + μ ≠ 0`), and `ω S* = (ε + μ) S_q*`.
theorem Λ_eq {p : Parameters} (hμ : p.μ ≠ 0) (hε : p.ε + p.ω + p.μ ≠ 0) :
    p.Λ = (p.ω + p.μ) * p.Sstar - p.ε * p.Sqstar := by
  unfold Parameters.Sstar Parameters.Sqstar
  field_simp
  ring

theorem ω_mul_Sstar {p : Parameters} : p.ω * p.Sstar = (p.ε + p.μ) * p.Sqstar := by
  unfold Parameters.Sstar Parameters.Sqstar
  ring

theorem Sstar_add_Sqstar {p : Parameters} (hμ : p.μ ≠ 0) (hε : p.ε + p.ω + p.μ ≠ 0) :
    p.Sstar + p.Sqstar = p.Λ / p.μ := by
  unfold Parameters.Sstar Parameters.Sqstar
  field_simp
  ring

-- The disease-free state is an equilibrium (`μ ≠ 0`, `ε + ω + μ ≠ 0`).
theorem field_dfe {p : Parameters} (hμ : p.μ ≠ 0) (hε : p.ε + p.ω + p.μ ≠ 0) :
    field p (dfe p) = 0 := by
  funext j
  rcases j with j | j
  · fin_cases j <;> simp [field, dfe, forceOfInfection]
  · fin_cases j
    · simp only [field, dfe, forceOfInfection]
      simp
      linarith [Λ_eq hμ hε]
    · simp [field, dfe, ω_mul_Sstar]
    · simp [field, dfe]

-- The Jacobian of the field at the disease-free equilibrium is `jacobian p`.
theorem hasFDerivAt_field_dfe (p : Parameters) :
    HasFDerivAt (field p) (LinearMap.toContinuousLinearMap (Matrix.toLin' (jacobian p)))
      (dfe p) := by
  set x₀ := dfe p
  have dE := hasFDerivAt_apply (𝕜 := ℝ) (.inl (0 : Fin 5)) x₀
  have dI := hasFDerivAt_apply (𝕜 := ℝ) (.inl (1 : Fin 5)) x₀
  have dA := hasFDerivAt_apply (𝕜 := ℝ) (.inl (2 : Fin 5)) x₀
  have dQ := hasFDerivAt_apply (𝕜 := ℝ) (.inl (3 : Fin 5)) x₀
  have dH := hasFDerivAt_apply (𝕜 := ℝ) (.inl (4 : Fin 5)) x₀
  have dS := hasFDerivAt_apply (𝕜 := ℝ) (.inr (0 : Fin 3)) x₀
  have dSq := hasFDerivAt_apply (𝕜 := ℝ) (.inr (1 : Fin 3)) x₀
  have dR := hasFDerivAt_apply (𝕜 := ℝ) (.inr (2 : Fin 3)) x₀
  have dlam := ((dI.add (dA.const_mul p.η)).add (dH.const_mul p.ρ)).const_mul p.b
  have dlamS := dlam.mul dS
  have hΛ := hasFDerivAt_const (𝕜 := ℝ) (c := p.Λ) x₀
  apply hasFDerivAt_pi''
  intro j
  rcases j with j | j
  · fin_cases j
    · convert dlamS.sub (dE.const_mul p.g₁) using 1
      · rfl
      apply ContinuousLinearMap.ext
      intro y
      simp [jacobian, newInfectionMatrix, transferMatrix, Matrix.toLin'_apply, Matrix.mulVec,
        dotProduct, Fintype.sum_sum_type, Fin.sum_univ_five, x₀, dfe]
      ring
    · convert (dE.const_mul (p.θ₁ * p.σ)).sub (dI.const_mul p.g₂) using 1
      · rfl
      apply ContinuousLinearMap.ext
      intro y
      simp [jacobian, newInfectionMatrix, transferMatrix, Matrix.toLin'_apply, Matrix.mulVec,
        dotProduct, Fintype.sum_sum_type, Fin.sum_univ_five]
      ring
    · convert (dE.const_mul (p.θ₂ * p.σ)).sub (dA.const_mul p.g₃) using 1
      · rfl
      apply ContinuousLinearMap.ext
      intro y
      simp [jacobian, newInfectionMatrix, transferMatrix, Matrix.toLin'_apply, Matrix.mulVec,
        dotProduct, Fintype.sum_sum_type, Fin.sum_univ_five]
      ring
    · convert (dE.const_mul (p.θ₃ * p.σ + p.φ₂)).sub (dQ.const_mul p.g₄) using 1
      · rfl
      apply ContinuousLinearMap.ext
      intro y
      simp [jacobian, newInfectionMatrix, transferMatrix, Matrix.toLin'_apply, Matrix.mulVec,
        dotProduct, Fintype.sum_sum_type, Fin.sum_univ_five]
      ring
    · convert (((dI.const_mul p.g₅).add (dA.const_mul p.φ₃)).add (dQ.const_mul p.αq)).sub
        (dH.const_mul p.g₆) using 1
      · rfl
      apply ContinuousLinearMap.ext
      intro y
      simp [jacobian, newInfectionMatrix, transferMatrix, Matrix.toLin'_apply, Matrix.mulVec,
        dotProduct, Fintype.sum_sum_type, Fin.sum_univ_five]
      ring
  · fin_cases j
    · convert ((hΛ.sub dlamS).sub (dS.const_mul (p.ω + p.μ))).add (dSq.const_mul p.ε) using 1
      · rfl
      apply ContinuousLinearMap.ext
      intro y
      simp [jacobian, crossBlock, uninfectedBlock, Matrix.toLin'_apply, Matrix.mulVec,
        dotProduct, Fintype.sum_sum_type, Fin.sum_univ_five, Fin.sum_univ_three, x₀, dfe]
      ring
    · convert (dS.const_mul p.ω).sub (dSq.const_mul (p.ε + p.μ)) using 1
      · rfl
      apply ContinuousLinearMap.ext
      intro y
      simp [jacobian, crossBlock, uninfectedBlock, Matrix.toLin'_apply, Matrix.mulVec,
        dotProduct, Fintype.sum_sum_type, Fin.sum_univ_five, Fin.sum_univ_three]
      ring
    · convert ((((dH.const_mul (p.γh + p.φ₅)).add (dQ.const_mul p.γq)).add
        (dI.const_mul p.γi)).add (dA.const_mul p.γa)).sub (dR.const_mul p.μ) using 1
      · rfl
      apply ContinuousLinearMap.ext
      intro y
      simp [jacobian, crossBlock, uninfectedBlock, Matrix.toLin'_apply, Matrix.mulVec,
        dotProduct, Fintype.sum_sum_type, Fin.sum_univ_five, Fin.sum_univ_three]
      ring

-- The uninfected block is Hurwitz (`μ > 0`, `ω, ε ≥ 0`): its eigenvalues are `-μ` and the
-- roots of `z² + (ω + ε + 2 μ) z + μ (ω + ε + μ)`.
theorem uninfectedBlock_isHurwitz {p : Parameters} (hμ : 0 < p.μ) (hω : 0 ≤ p.ω)
    (hε : 0 ≤ p.ε) : (uninfectedBlock p).IsHurwitz := by
  intro z hz
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    Matrix.det_fin_three] at hz
  simp only [uninfectedBlock, neg_add_rev, Complex.coe_algebraMap, Fin.isValue,
    Matrix.sub_apply, algebraMap_matrix_apply, ↓reduceIte, Algebra.algebraMap_self,
    RingHom.id_apply, map_apply, of_apply, cons_val', cons_val_zero, cons_val_fin_one,
    Complex.ofReal_add, Complex.ofReal_neg, cons_val_one, cons_val, sub_neg_eq_add, Fin.reduceEq,
    Complex.ofReal_zero, sub_self, mul_zero, sub_zero, zero_ne_one, zero_sub, one_ne_zero, mul_neg,
    neg_mul, neg_neg, add_zero, zero_mul, neg_zero] at hz
  have h : (z + p.μ) * (z ^ 2 - ((-(p.ω + p.ε + 2 * p.μ) : ℝ) : ℂ) * z +
      ((p.μ * (p.ω + p.ε + p.μ) : ℝ) : ℂ)) = 0 := by
    push_cast
    linear_combination hz
  rcases mul_eq_zero.1 h with h1 | h2
  · rw [show z = -p.μ by linear_combination h1]
    simpa using hμ
  · exact MathlibExt.Biology.Dynamics.PlanarStability.IsCharRoot.re_neg h2
      (by linarith) (by positivity)

/-! ### Scalar comparison lemmas -/

-- A function whose derivative is nonpositive on `[0, T]` does not exceed its initial value there.
private theorem le_initial_of_hasDerivAt {u u' : ℝ → ℝ} {T : ℝ}
    (hu : ∀ t ∈ Icc 0 T, HasDerivAt u (u' t) t) (h : ∀ t ∈ Icc 0 T, u' t ≤ 0) :
    ∀ t ∈ Icc 0 T, u t ≤ u 0 := by
  have hanti : AntitoneOn u (Icc 0 T) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (fun t ht => (hu t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hu t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => h t (interior_subset ht))
  intro t ht
  exact hanti ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1

/-! ### The feasible region -/

/-- **Feasible region of the SEIAQHR model with five interventions** (the source's Eq. (4), in
the nonnegative orthant): the states whose eight compartments are nonnegative and whose total
population `N = E + I + A + Q + H + S + S_q + R` is at most `Λ / μ`. -/
def feasibleRegion (p : Parameters) : Set (Fin 5 ⊕ Fin 3 → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ p.Λ / p.μ}

-- The total population changes at the rate `Λ - μ N - d (I + H)`.
theorem sum_field (p : Parameters) (x : Fin 5 ⊕ Fin 3 → ℝ) :
    ∑ i, field p x i = p.Λ - p.μ * ∑ i, x i - p.d * (x (.inl 1) + x (.inl 4)) := by
  simp [field, Fintype.sum_sum_type, Fin.sum_univ_five, Fin.sum_univ_three, Parameters.g₁,
    Parameters.g₂, Parameters.g₃, Parameters.g₄, Parameters.g₅, Parameters.g₆, Parameters.θ₃]
  ring

-- The field is smooth: its components are polynomials.
theorem field_contDiff (p : Parameters) {n : WithTop ℕ∞} : ContDiff ℝ n (field p) := by
  refine contDiff_pi.2 fun j => ?_
  rcases j with j | j <;> fin_cases j <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, field_inl_zero,
      field_inl_one, field_inl_two, field_inl_three, field_inl_four, field_inr_zero,
      field_inr_one, field_inr_two, forceOfInfection] <;>
    fun_prop

-- The boundary sign: a component that vanishes at a nonnegative state does not decrease.
theorem field_nonneg_of_eq_zero {p : Parameters} (hp : p.IsAdmissible)
    {y : Fin 5 ⊕ Fin 3 → ℝ} (hy : ∀ i, 0 ≤ y i) (i : Fin 5 ⊕ Fin 3) (hi : y i = 0) :
    0 ≤ field p y i := by
  have h0 := hy (.inl 0); have h1 := hy (.inl 1); have h2 := hy (.inl 2)
  have h3 := hy (.inl 3); have h4 := hy (.inl 4); have h5 := hy (.inr 0)
  have h6 := hy (.inr 1); have h7 := hy (.inr 2)
  have hσ := hp.σ_pos.le
  have hlam : 0 ≤ forceOfInfection p y := mul_nonneg hp.b_nonneg
    (add_nonneg (add_nonneg h1 (mul_nonneg hp.η_nonneg h2)) (mul_nonneg hp.ρ_nonneg h4))
  rcases i with i | i <;> fin_cases i <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, field_inl_zero,
      field_inl_one, field_inl_two, field_inl_three, field_inl_four, field_inr_zero,
      field_inr_one, field_inr_two] at hi ⊢ <;>
    rw [hi]
  · simpa using mul_nonneg hlam h5
  · simpa using mul_nonneg (mul_nonneg hp.θ₁_nonneg hσ) h0
  · simpa using mul_nonneg (mul_nonneg hp.θ₂_nonneg hσ) h0
  · simpa using mul_nonneg (add_nonneg (mul_nonneg hp.θ₃_nonneg hσ) hp.φ₂_mem.1) h0
  · simpa using add_nonneg (add_nonneg (mul_nonneg hp.g₅_nonneg h1)
      (mul_nonneg hp.φ₃_mem.1 h2)) (mul_nonneg hp.αq_nonneg h3)
  · simpa using add_nonneg hp.Λ_pos.le (mul_nonneg hp.ε_nonneg h6)
  · simpa using mul_nonneg hp.ω_nonneg h5
  · simpa using add_nonneg (add_nonneg (add_nonneg
      (mul_nonneg (add_nonneg hp.γh_nonneg hp.φ₅_mem.1) h4) (mul_nonneg hp.γq_nonneg h3))
      (mul_nonneg hp.γi_nonneg h1)) (mul_nonneg hp.γa_nonneg h2)

-- Solutions on `[0, T]` that start in the feasible region stay in it (the source's Lemmas 1
-- and 2).
theorem mapsTo_feasibleRegion {p : Parameters} (hp : p.IsAdmissible)
    {x : ℝ → Fin 5 ⊕ Fin 3 → ℝ} {T : ℝ} (hx : ∀ t ∈ Icc 0 T, HasDerivAt x (field p (x t)) t)
    (h0 : x 0 ∈ feasibleRegion p) : ∀ t ∈ Icc 0 T, x t ∈ feasibleRegion p := by
  have hnn : ∀ t ∈ Icc 0 T, ∀ i, 0 ≤ x t i := fun t ht =>
    MetaMathlibExt.orthant_invariant_of_boundary_nonneg
      (field_contDiff p (n := 1)).locallyLipschitz
      (fun y hy i hi => field_nonneg_of_eq_zero hp hy i hi) (convex_Icc 0 T) hx
      ⟨le_rfl, ht.1.trans ht.2⟩ h0.1 t ht ht.1
  refine fun t ht => ⟨hnn t ht, ?_⟩
  have hμ := hp.μ_pos
  have hN : ∀ s ∈ Icc 0 t, HasDerivAt (fun s => (∑ i, x s i - p.Λ / p.μ) * Real.exp (p.μ * s))
      (-(p.d * (x s (.inl 1) + x s (.inl 4))) * Real.exp (p.μ * s)) s := by
    intro s hs
    have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    have hsum : HasDerivAt (fun s => ∑ i, x s i) (∑ i, field p (x s) i) s :=
      HasDerivAt.fun_sum fun i _ => hasDerivAt_pi.1 (hx s hsT) i
    have he : HasDerivAt (fun s => Real.exp (p.μ * s)) (Real.exp (p.μ * s) * p.μ) s := by
      simpa using ((hasDerivAt_id s).const_mul p.μ).exp
    refine ((hsum.sub_const _).mul he).congr_deriv ?_
    rw [sum_field]
    field_simp
    ring
  have hle := le_initial_of_hasDerivAt hN (fun s hs => by
    have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    have := mul_nonneg hp.d_nonneg (add_nonneg (hnn s hsT (.inl 1)) (hnn s hsT (.inl 4)))
    nlinarith [Real.exp_pos (p.μ * s)]) t ⟨ht.1, le_rfl⟩
  simp only [mul_zero, Real.exp_zero, mul_one] at hle
  have h1 : (∑ i, x t i - p.Λ / p.μ) * Real.exp (p.μ * t) ≤ 0 := hle.trans (by linarith [h0.2])
  by_contra hcon
  have := mul_pos (sub_pos.2 (not_le.1 hcon)) (Real.exp_pos (p.μ * t))
  linarith

-- The feasible region is compact.
theorem isCompact_feasibleRegion (p : Parameters) : IsCompact (feasibleRegion p) := by
  refine (isCompact_Icc (a := (0 : Fin 5 ⊕ Fin 3 → ℝ)) (b := fun _ => p.Λ / p.μ)
    ).of_isClosed_subset ?_ ?_
  · have h1 : IsClosed {x : Fin 5 ⊕ Fin 3 → ℝ | ∀ i, 0 ≤ x i} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed {x : Fin 5 ⊕ Fin 3 → ℝ | ∑ i, x i ≤ p.Λ / p.μ} :=
      isClosed_le (by fun_prop) continuous_const
    exact h1.inter h2
  · rintro x ⟨hx, hsum⟩
    refine ⟨hx, fun i => ?_⟩
    calc x i ≤ ∑ j, x j := Finset.single_le_sum (fun j _ => hx j) (Finset.mem_univ i)
      _ ≤ _ := hsum

-- Points of the feasible region lie in the closed ball of radius `Λ / μ` about `0`.
theorem feasibleRegion_subset_closedBall (p : Parameters) :
    feasibleRegion p ⊆ Metric.closedBall 0 (p.Λ / p.μ) := by
  rintro x ⟨hx, hsum⟩
  have hle : ∀ i, x i ≤ p.Λ / p.μ := fun i =>
    (Finset.single_le_sum (fun j _ => hx j) (Finset.mem_univ i)).trans hsum
  have h0 : 0 ≤ p.Λ / p.μ := (hx (.inl 0)).trans (hle (.inl 0))
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg h0]
  intro i
  rw [Real.norm_eq_abs, abs_of_nonneg (hx i)]
  exact hle i

-- The field is Lipschitz on the feasible region.
theorem exists_lipschitzOnWith_feasibleRegion (p : Parameters) :
    ∃ L, LipschitzOnWith L (field p) (feasibleRegion p) := by
  obtain ⟨L, hL⟩ := ((field_contDiff p (n := 1)).contDiffOn
    (s := Metric.closedBall 0 (p.Λ / p.μ))).exists_lipschitzOnWith one_ne_zero
    (convex_closedBall _ _) (isCompact_closedBall _ _)
  exact ⟨L, hL.mono (feasibleRegion_subset_closedBall p)⟩

-- The uncurried field satisfies the spacetime local Lipschitz hypothesis of
-- `ode_maximal_solution_exit_compact` on `univ`.
private theorem field_locallyLipschitz' (p : Parameters) (q : ℝ × (Fin 5 ⊕ Fin 3 → ℝ)) :
    ∃ C : NNReal, ∃ s ∈ 𝓝 q, ∀ t : ℝ, ∀ x y : Fin 5 ⊕ Fin 3 → ℝ,
      (t, x) ∈ s ∩ univ → (t, y) ∈ s ∩ univ →
        dist ((fun q : ℝ × (Fin 5 ⊕ Fin 3 → ℝ) => field p q.2) (t, x))
          ((fun q : ℝ × (Fin 5 ⊕ Fin 3 → ℝ) => field p q.2) (t, y)) ≤ C * dist x y := by
  obtain ⟨C, hC⟩ := ((field_contDiff p (n := 1)).contDiffOn
    (s := Metric.closedBall q.2 1)).exists_lipschitzOnWith one_ne_zero (convex_closedBall _ _)
    (isCompact_closedBall _ _)
  refine ⟨C, univ ×ˢ Metric.closedBall q.2 1,
    prod_mem_nhds univ_mem (Metric.closedBall_mem_nhds _ one_pos), ?_⟩
  rintro t x y ⟨⟨-, hx⟩, -⟩ ⟨⟨-, hy⟩, -⟩
  exact hC.dist_le_mul x hx y hy

-- Every state of the feasible region starts a solution on `[0, ∞)` that stays in it.
theorem exists_solution {p : Parameters} (hp : p.IsAdmissible) {x₀ : Fin 5 ⊕ Fin 3 → ℝ}
    (h₀ : x₀ ∈ feasibleRegion p) :
    ∃ x : ℝ → Fin 5 ⊕ Fin 3 → ℝ, x 0 = x₀ ∧ (∀ t, 0 ≤ t → HasDerivAt x (field p (x t)) t) ∧
      ∀ t, 0 ≤ t → x t ∈ feasibleRegion p := by
  obtain ⟨J, α, hα0, -, h0J, hJc, hαd, hexit⟩ :=
    MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_maximal_solution_exit_compact univ
      (fun q : ℝ × (Fin 5 ⊕ Fin 3 → ℝ) => field p q.2) 0 x₀ isOpen_univ trivial
      ((field_contDiff p (n := 0)).continuous.comp continuous_snd).continuousOn
      (fun q _ => field_locallyLipschitz' p q)
  have hd : ∀ t ∈ J, HasDerivAt α (field p (α t)) t := fun t ht => (hαd t ht).2
  have hinv : ∀ T ∈ J, ∀ t ∈ Icc 0 T, α t ∈ feasibleRegion p := fun T hT =>
    mapsTo_feasibleRegion hp (fun t ht => hd t (hJc 0 h0J T hT ht)) (hα0 ▸ h₀)
  have hglobal : Ici 0 ⊆ J := by
    intro T hT0
    by_contra hTJ
    obtain ⟨⟨c, hcJ, hc⟩, -⟩ := hexit (Icc 0 T ×ˢ feasibleRegion p)
      (isCompact_Icc.prod (isCompact_feasibleRegion p)) (subset_univ _)
    have htJ : max c 0 ∈ J := by rcases max_choice c 0 with h | h <;> rw [h] <;> assumption
    set t := max c 0
    have ht0 : 0 ≤ t := le_max_right _ _
    have htT : t ≤ T := by
      by_contra h
      exact hTJ (hJc 0 h0J t htJ ⟨hT0, (not_le.1 h).le⟩)
    exact hc t htJ (le_max_left _ _) ⟨⟨ht0, htT⟩, hinv t htJ t ⟨ht0, le_rfl⟩⟩
  exact ⟨α, hα0, fun t ht => hd t (hglobal ht), fun t ht => hinv t (hglobal ht) t ⟨ht, le_rfl⟩⟩

/-! ### Bounds along solutions in the feasible region -/

-- In the feasible region, `S + S_q ≤ S* + S_q*`.
theorem susceptible_add_le {p : Parameters} (hp : p.IsAdmissible) {y : Fin 5 ⊕ Fin 3 → ℝ}
    (hy : y ∈ feasibleRegion p) : y (.inr 0) + y (.inr 1) ≤ p.Sstar + p.Sqstar := by
  obtain ⟨hnn, hsum⟩ := hy
  rw [Sstar_add_Sqstar hp.μ_pos.ne' (by linarith [hp.ε_nonneg, hp.ω_nonneg, hp.μ_pos])]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_five, Fin.sum_univ_three] at hsum
  linarith [hnn (.inl 0), hnn (.inl 1), hnn (.inl 2), hnn (.inl 3), hnn (.inl 4), hnn (.inr 2)]

-- In the feasible region, every compartment is at most `Λ / μ`.
theorem le_of_mem_feasibleRegion {p : Parameters} {y : Fin 5 ⊕ Fin 3 → ℝ}
    (hy : y ∈ feasibleRegion p) (i : Fin 5 ⊕ Fin 3) : y i ≤ p.Λ / p.μ :=
  (Finset.single_le_sum (fun j _ => hy.1 j) (Finset.mem_univ i)).trans hy.2

-- The susceptible excess `S - S*` decays along solutions in the feasible region:
-- `S t - S* ≤ |S 0 - S*| · e^{-(ω + ε + μ) t}`.
theorem susceptible_sub_le {p : Parameters} (hp : p.IsAdmissible) {x : ℝ → Fin 5 ⊕ Fin 3 → ℝ}
    (hx : ∀ t, 0 ≤ t → HasDerivAt x (field p (x t)) t)
    (hΩ : ∀ t, 0 ≤ t → x t ∈ feasibleRegion p) (t : ℝ) (ht : 0 ≤ t) :
    x t (.inr 0) - p.Sstar ≤
      |x 0 (.inr 0) - p.Sstar| * Real.exp (-((p.ω + p.ε + p.μ) * t)) := by
  have hk : 0 < p.ω + p.ε + p.μ := by linarith [hp.ω_nonneg, hp.ε_nonneg, hp.μ_pos]
  have hΛ := Λ_eq hp.μ_pos.ne' (by linarith [hp.ε_nonneg, hp.ω_nonneg, hp.μ_pos] :
    p.ε + p.ω + p.μ ≠ 0)
  have h := MathlibExt.Analysis.ODE.ComparisonBounds.le_of_decay
    (w := fun s => x s (.inr 0) - p.Sstar) (a := fun _ => p.ω + p.ε + p.μ)
    (g := fun s => field p (x s) (.inr 0) + (p.ω + p.ε + p.μ) * (x s (.inr 0) - p.Sstar))
    (G := 0) hk le_rfl
    (fun s hs => ((hasDerivAt_pi.1 (hx s hs) (.inr 0)).sub_const _).congr_deriv (by ring))
    (fun _ _ => le_rfl) (fun s hs => by
      have hS := susceptible_add_le hp (hΩ s hs)
      have hlamS : 0 ≤ forceOfInfection p (x s) * x s (.inr 0) := mul_nonneg
        (mul_nonneg hp.b_nonneg (add_nonneg (add_nonneg ((hΩ s hs).1 (.inl 1))
          (mul_nonneg hp.η_nonneg ((hΩ s hs).1 (.inl 2))))
          (mul_nonneg hp.ρ_nonneg ((hΩ s hs).1 (.inl 4))))) ((hΩ s hs).1 (.inr 0))
      have hε := mul_le_mul_of_nonneg_left (show x s (.inr 1) - p.Sqstar ≤
        -(x s (.inr 0) - p.Sstar) by linarith) hp.ε_nonneg
      simp only [field_inr_zero]
      nlinarith) ht
  simpa only [neg_mul, zero_div, add_zero] using h

-- The coefficients `a₂, …, a₅` of the source's Lyapunov function (Eq. (25)); `a₁ = g₆`.
noncomputable def Parameters.a₂ (p : Parameters) : ℝ := p.b * p.Sstar * (p.g₅ * p.ρ + p.g₆) / p.g₂
noncomputable def Parameters.a₃ (p : Parameters) : ℝ :=
  p.b * p.Sstar * (p.g₆ * p.η + p.φ₃ * p.ρ) / p.g₃
noncomputable def Parameters.a₄ (p : Parameters) : ℝ := p.b * p.Sstar * p.ρ * p.αq / p.g₄
noncomputable def Parameters.a₅ (p : Parameters) : ℝ := p.b * p.Sstar * p.ρ

-- The source's Lyapunov function `L = a₁ E + a₂ I + a₃ A + a₄ Q + a₅ H` (Eq. (26)).
noncomputable def lyapunov (p : Parameters) (x : Fin 5 ⊕ Fin 3 → ℝ) : ℝ :=
  p.g₆ * x (.inl 0) + p.a₂ * x (.inl 1) + p.a₃ * x (.inl 2) + p.a₄ * x (.inl 3) +
    p.a₅ * x (.inl 4)

-- Its rate along the field: `L' = g₁ g₆ (R_c - 1) E + g₆ (1 - φ₁) β (S - S*) (I + η A + ρ H)`.
theorem lyapunov_rate {p : Parameters} (hp : p.IsAdmissible) (x : Fin 5 ⊕ Fin 3 → ℝ) :
    p.g₆ * field p x (.inl 0) + p.a₂ * field p x (.inl 1) + p.a₃ * field p x (.inl 2) +
        p.a₄ * field p x (.inl 3) + p.a₅ * field p x (.inl 4) =
      p.g₁ * p.g₆ * (Rc p - 1) * x (.inl 0) +
        p.g₆ * p.b * (x (.inr 0) - p.Sstar) *
          (x (.inl 1) + p.η * x (.inl 2) + p.ρ * x (.inl 4)) := by
  have h1 := hp.g₁_pos.ne'; have h2 := hp.g₂_pos.ne'; have h3 := hp.g₃_pos.ne'
  have h4 := hp.g₄_pos.ne'; have h6 := hp.g₆_pos.ne'
  simp only [field_inl_zero, field_inl_one, field_inl_two, field_inl_three, field_inl_four,
    forceOfInfection, Parameters.a₂, Parameters.a₃, Parameters.a₄, Parameters.a₅, Rc]
  field_simp
  ring

-- The derivative of the Lyapunov function along a solution.
theorem hasDerivAt_lyapunov {p : Parameters} (hp : p.IsAdmissible) {x : ℝ → Fin 5 ⊕ Fin 3 → ℝ}
    {t : ℝ} (hx : HasDerivAt x (field p (x t)) t) :
    HasDerivAt (fun s => lyapunov p (x s))
      (p.g₁ * p.g₆ * (Rc p - 1) * x t (.inl 0) +
        p.g₆ * p.b * (x t (.inr 0) - p.Sstar) *
          (x t (.inl 1) + p.η * x t (.inl 2) + p.ρ * x t (.inl 4))) t := by
  have hc : ∀ j, HasDerivAt (fun s => x s j) (field p (x t) j) t := fun j => hasDerivAt_pi.1 hx j
  rw [← lyapunov_rate hp]
  exact (((((hc (.inl 0)).const_mul p.g₆).add ((hc (.inl 1)).const_mul p.a₂)).add
    ((hc (.inl 2)).const_mul p.a₃)).add ((hc (.inl 3)).const_mul p.a₄)).add
    ((hc (.inl 4)).const_mul p.a₅)

/-! ### Stability of the disease-free equilibrium for `R_c ≤ 1` -/

/-- **Solutions of the SEIAQHR model with five interventions**: maps
`x : ℝ → Fin 5 ⊕ Fin 3 → ℝ` with two-sided derivative `field p (x t)` at every `t ≥ 0`. -/
def IsSolution (p : Parameters) (x : ℝ → Fin 5 ⊕ Fin 3 → ℝ) : Prop :=
  ∀ t, 0 ≤ t → HasDerivAt x (field p (x t)) t

-- `I + η A + ρ H` lies in `[0, (1 + η + ρ) Λ / μ]` on the feasible region.
private theorem infectious_mem {p : Parameters} (hp : p.IsAdmissible) {y : Fin 5 ⊕ Fin 3 → ℝ}
    (hy : y ∈ feasibleRegion p) :
    0 ≤ y (.inl 1) + p.η * y (.inl 2) + p.ρ * y (.inl 4) ∧
      y (.inl 1) + p.η * y (.inl 2) + p.ρ * y (.inl 4) ≤ (1 + p.η + p.ρ) * (p.Λ / p.μ) := by
  have h1 := hy.1 (.inl 1); have h2 := hy.1 (.inl 2); have h4 := hy.1 (.inl 4)
  have h1' := le_of_mem_feasibleRegion hy (.inl 1)
  have h2' := mul_le_mul_of_nonneg_left (le_of_mem_feasibleRegion hy (.inl 2)) hp.η_nonneg
  have h4' := mul_le_mul_of_nonneg_left (le_of_mem_feasibleRegion hy (.inl 4)) hp.ρ_nonneg
  refine ⟨by have := mul_nonneg hp.η_nonneg h2; have := mul_nonneg hp.ρ_nonneg h4; linarith, ?_⟩
  linarith

-- Along a solution in the feasible region with `R_c ≤ 1`, the Lyapunov function plus
-- `g₆ (1 - φ₁) β M m / (ω + ε + μ) · e^{-(ω + ε + μ) t}` is nonincreasing, where
-- `M = (1 + η + ρ) Λ / μ` and `m = |S 0 - S*|`.
private theorem antitoneOn_lyapunov {p : Parameters} (hp : p.IsAdmissible) (hRc : Rc p ≤ 1)
    {x : ℝ → Fin 5 ⊕ Fin 3 → ℝ} (hx : IsSolution p x)
    (hΩ : ∀ t, 0 ≤ t → x t ∈ feasibleRegion p) :
    AntitoneOn (fun u => lyapunov p (x u) + p.g₆ * p.b * ((1 + p.η + p.ρ) * (p.Λ / p.μ)) *
      |x 0 (.inr 0) - p.Sstar| / (p.ω + p.ε + p.μ) *
        Real.exp (-((p.ω + p.ε + p.μ) * u))) (Ici 0) := by
  set m := |x 0 (.inr 0) - p.Sstar| with hm
  set M := (1 + p.η + p.ρ) * (p.Λ / p.μ) with hM
  set k := p.ω + p.ε + p.μ with hk_def
  have hm0 : 0 ≤ m := abs_nonneg _
  have hgb : 0 ≤ p.g₆ * p.b := mul_nonneg hp.g₆_pos.le hp.b_nonneg
  have hw : ∀ u, 0 ≤ u → HasDerivAt (fun u => lyapunov p (x u) +
      p.g₆ * p.b * M * m / k * Real.exp (-(k * u)))
      (p.g₁ * p.g₆ * (Rc p - 1) * x u (.inl 0) + p.g₆ * p.b * (x u (.inr 0) - p.Sstar) *
        (x u (.inl 1) + p.η * x u (.inl 2) + p.ρ * x u (.inl 4)) -
        p.g₆ * p.b * M * m * Real.exp (-(k * u))) u := by
    intro u hu
    have he : HasDerivAt (fun u => Real.exp (-(k * u))) (Real.exp (-(k * u)) * (-k)) u := by
      simpa using (((hasDerivAt_id u).const_mul k).neg).exp
    have hk : k ≠ 0 := by
      rw [hk_def]; have := hp.ω_nonneg; have := hp.ε_nonneg; have := hp.μ_pos; positivity
    refine ((hasDerivAt_lyapunov hp (hx u hu)).add (he.const_mul _)).congr_deriv ?_
    field_simp
    ring
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (fun u hu => (hw u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hw u (interior_subset hu)).hasDerivWithinAt) (fun u hu => ?_)
  have hu0 : 0 ≤ u := interior_subset hu
  obtain ⟨hs0, hsM⟩ := infectious_mem hp (hΩ u hu0)
  set e := Real.exp (-(k * u)) with he
  set J := x u (.inl 1) + p.η * x u (.inl 2) + p.ρ * x u (.inl 4) with hJ
  have hE : p.g₁ * p.g₆ * (Rc p - 1) * x u (.inl 0) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      (mul_pos hp.g₁_pos hp.g₆_pos).le (by linarith)) ((hΩ u hu0).1 (.inl 0))
  have hP : x u (.inr 0) - p.Sstar ≤ m * e := susceptible_sub_le hp hx hΩ u hu0
  have hB1 : p.g₆ * p.b * (x u (.inr 0) - p.Sstar) * J ≤ p.g₆ * p.b * (m * e) * J :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP hgb) hs0
  have hB2 : p.g₆ * p.b * (m * e) * J ≤ p.g₆ * p.b * (m * e) * M :=
    mul_le_mul_of_nonneg_left hsM (mul_nonneg hgb (mul_nonneg hm0 (Real.exp_pos _).le))
  have heq : p.g₆ * p.b * (m * e) * M = p.g₆ * p.b * M * m * e := by ring
  linarith

-- Along a solution in the feasible region with `R_c ≤ 1`, the Lyapunov function grows by at
-- most `g₆ (1 - φ₁) β M m / (ω + ε + μ)`, where `M = (1 + η + ρ) Λ / μ` and
-- `m = |S 0 - S*|`.
private theorem lyapunov_le {p : Parameters} (hp : p.IsAdmissible) (hRc : Rc p ≤ 1)
    {x : ℝ → Fin 5 ⊕ Fin 3 → ℝ} (hx : IsSolution p x)
    (hΩ : ∀ t, 0 ≤ t → x t ∈ feasibleRegion p) (t : ℝ) (ht : 0 ≤ t) :
    lyapunov p (x t) ≤ lyapunov p (x 0) + p.g₆ * p.b * ((1 + p.η + p.ρ) * (p.Λ / p.μ)) *
      |x 0 (.inr 0) - p.Sstar| / (p.ω + p.ε + p.μ) := by
  have hle := antitoneOn_lyapunov hp hRc hx hΩ (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
  have hM0 : 0 ≤ (1 + p.η + p.ρ) * (p.Λ / p.μ) := by
    have := hp.η_nonneg; have := hp.ρ_nonneg; have := div_nonneg hp.Λ_pos.le hp.μ_pos.le
    positivity
  have hk : 0 < p.ω + p.ε + p.μ := by linarith [hp.ω_nonneg, hp.ε_nonneg, hp.μ_pos]
  have hpos : 0 ≤ p.g₆ * p.b * ((1 + p.η + p.ρ) * (p.Λ / p.μ)) *
      |x 0 (.inr 0) - p.Sstar| / (p.ω + p.ε + p.μ) *
        Real.exp (-((p.ω + p.ε + p.μ) * t)) := by
    have := Real.exp_pos (-((p.ω + p.ε + p.μ) * t)); have := hp.g₆_pos; have := hp.b_nonneg
    have := abs_nonneg (x 0 (.inr 0) - p.Sstar)
    positivity
  simp only [mul_zero, neg_zero, Real.exp_zero, mul_one] at hle
  linarith

-- Linear relaxation with an input proportional to `r`
-- (`MathlibExt.Analysis.ODE.ComparisonBounds.le_of_decay`): if `u' ≤ -a u + c r` on `[0, ∞)`,
-- with `a > 0`, `c, r ≥ 0` and `|u 0| ≤ r`, then `u ≤ (1 + c / a) · r`.
private theorem le_mul_of_relax {u u' : ℝ → ℝ} {a c r : ℝ} (ha : 0 < a) (hc : 0 ≤ c)
    (hr : 0 ≤ r) (hu : ∀ t, 0 ≤ t → HasDerivAt u (u' t) t)
    (h : ∀ t, 0 ≤ t → u' t ≤ -a * u t + c * r) (h0 : |u 0| ≤ r) (t : ℝ) (ht : 0 ≤ t) :
    u t ≤ (1 + c / a) * r := by
  have h1 := MathlibExt.Analysis.ODE.ComparisonBounds.le_of_decay (w := u) (a := fun _ => a)
    (g := fun s => u' s + a * u s) (G := c * r) ha (mul_nonneg hc hr)
    (fun s hs => (hu s hs).congr_deriv (by ring)) (fun _ _ => le_rfl)
    (fun s hs => by linarith [h s hs]) ht
  have he : Real.exp (-a * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have h2 : |u 0| * Real.exp (-a * t) ≤ r := (mul_le_of_le_one_right (abs_nonneg _) he).trans h0
  have h3 : c * r / a = c / a * r := by ring
  have h4 : (1 + c / a) * r = r + c / a * r := by ring
  linarith

-- Linear relaxation from below: if `u' ≥ -a u - c r` on `[0, ∞)`, with `a > 0`, `c, r ≥ 0` and
-- `|u 0| ≤ K r`, then `u ≥ -(K + c / a) · r`.
private theorem neg_mul_le_of_relax {u u' : ℝ → ℝ} {a c r K : ℝ} (ha : 0 < a) (hc : 0 ≤ c)
    (hr : 0 ≤ r) (hu : ∀ t, 0 ≤ t → HasDerivAt u (u' t) t)
    (h : ∀ t, 0 ≤ t → -a * u t - c * r ≤ u' t) (h0 : |u 0| ≤ K * r) (t : ℝ) (ht : 0 ≤ t) :
    -((K + c / a) * r) ≤ u t := by
  have h1 := MathlibExt.Analysis.ODE.ComparisonBounds.le_of_decay (w := fun s => -u s)
    (a := fun _ => a) (g := fun s => -u' s - a * u s) (G := c * r) ha (mul_nonneg hc hr)
    (fun s hs => (hu s hs).neg.congr_deriv (by ring)) (fun _ _ => le_rfl)
    (fun s hs => by linarith [h s hs]) ht
  simp only [abs_neg] at h1
  have he : Real.exp (-a * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have h2 : |u 0| * Real.exp (-a * t) ≤ K * r :=
    (mul_le_of_le_one_right (abs_nonneg _) he).trans h0
  have h3 : c * r / a = c / a * r := by ring
  have h4 : (K + c / a) * r = K * r + c / a * r := by ring
  linarith

-- The components of a state differ from those of the disease-free equilibrium by at most the
-- (sup) distance.
private theorem abs_sub_dfe_le (p : Parameters) (y : Fin 5 ⊕ Fin 3 → ℝ) (j : Fin 5 ⊕ Fin 3) :
    |y j - dfe p j| ≤ ‖y - dfe p‖ := by
  simpa [Real.norm_eq_abs] using norm_le_pi_norm (y - dfe p) j

-- The components of the disease-free equilibrium.
theorem dfe_inl (p : Parameters) (j : Fin 5) : dfe p (.inl j) = 0 := rfl
theorem dfe_inr_zero (p : Parameters) : dfe p (.inr 0) = p.Sstar := rfl
theorem dfe_inr_one (p : Parameters) : dfe p (.inr 1) = p.Sqstar := rfl
theorem dfe_inr_two (p : Parameters) : dfe p (.inr 2) = 0 := rfl

-- An infected component of a state is at most its distance to the disease-free equilibrium.
private theorem abs_infected_le_norm (p : Parameters) (y : Fin 5 ⊕ Fin 3 → ℝ) (j : Fin 5) :
    |y (.inl j)| ≤ ‖y - dfe p‖ := by
  have := abs_sub_dfe_le p y (.inl j)
  rwa [dfe_inl, sub_zero] at this

private theorem infected_le_norm (p : Parameters) (y : Fin 5 ⊕ Fin 3 → ℝ) (j : Fin 5) :
    y (.inl j) ≤ ‖y - dfe p‖ :=
  (le_abs_self _).trans (abs_infected_le_norm p y j)

-- The exposed class stays within `C ‖x 0 - x*‖` for `R_c ≤ 1`.
private theorem exposed_le {p : Parameters} (hp : p.IsAdmissible) (hRc : Rc p ≤ 1) :
    ∃ C, 0 ≤ C ∧ ∀ x, IsSolution p x → x 0 ∈ feasibleRegion p →
      ∀ t, 0 ≤ t → x t (.inl 0) ≤ C * ‖x 0 - dfe p‖ := by
  have hb := hp.b_nonneg; have hS := hp.Sstar_pos.le; have hg₆ := hp.g₆_pos
  have hk : 0 < p.ω + p.ε + p.μ := by linarith [hp.ω_nonneg, hp.ε_nonneg, hp.μ_pos]
  have hM0 : 0 ≤ (1 + p.η + p.ρ) * (p.Λ / p.μ) := by
    have := hp.η_nonneg; have := hp.ρ_nonneg; have := div_nonneg hp.Λ_pos.le hp.μ_pos.le
    positivity
  have ha₂ : 0 ≤ p.a₂ := by
    unfold Parameters.a₂; have := hp.g₅_nonneg; have := hp.ρ_nonneg; have := hp.g₂_pos
    positivity
  have ha₃ : 0 ≤ p.a₃ := by
    unfold Parameters.a₃; have := hp.η_nonneg; have := hp.ρ_nonneg; have := hp.φ₃_mem.1
    have := hp.g₃_pos; positivity
  have ha₄ : 0 ≤ p.a₄ := by
    unfold Parameters.a₄; have := hp.ρ_nonneg; have := hp.αq_nonneg; have := hp.g₄_pos
    positivity
  have ha₅ : 0 ≤ p.a₅ := by unfold Parameters.a₅; have := hp.ρ_nonneg; positivity
  set A := p.g₆ + p.a₂ + p.a₃ + p.a₄ + p.a₅ with hA
  set B := p.g₆ * p.b * ((1 + p.η + p.ρ) * (p.Λ / p.μ)) / (p.ω + p.ε + p.μ) with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨(A + B) / p.g₆, by positivity, fun x hx h0 t ht => ?_⟩
  have hΩ : ∀ s, 0 ≤ s → x s ∈ feasibleRegion p := fun s hs =>
    mapsTo_feasibleRegion hp (fun u hu => hx u hu.1) h0 s ⟨hs, le_rfl⟩
  set r := ‖x 0 - dfe p‖ with hr_def
  have hr : 0 ≤ r := norm_nonneg _
  have hm : |x 0 (.inr 0) - p.Sstar| ≤ r := by
    have := abs_sub_dfe_le p (x 0) (.inr 0)
    rwa [dfe_inr_zero] at this
  have hL := lyapunov_le hp hRc hx hΩ t ht
  have hL0 : lyapunov p (x 0) ≤ A * r := by
    have h0' := mul_le_mul_of_nonneg_left (infected_le_norm p (x 0) 0) hg₆.le
    have h1' := mul_le_mul_of_nonneg_left (infected_le_norm p (x 0) 1) ha₂
    have h2' := mul_le_mul_of_nonneg_left (infected_le_norm p (x 0) 2) ha₃
    have h3' := mul_le_mul_of_nonneg_left (infected_le_norm p (x 0) 3) ha₄
    have h4' := mul_le_mul_of_nonneg_left (infected_le_norm p (x 0) 4) ha₅
    simp only [lyapunov, hA]
    linarith
  have hgE : p.g₆ * x t (.inl 0) ≤ lyapunov p (x t) := by
    have := mul_nonneg ha₂ ((hΩ t ht).1 (.inl 1))
    have := mul_nonneg ha₃ ((hΩ t ht).1 (.inl 2))
    have := mul_nonneg ha₄ ((hΩ t ht).1 (.inl 3))
    have := mul_nonneg ha₅ ((hΩ t ht).1 (.inl 4))
    simp only [lyapunov]
    linarith
  have hc : p.g₆ * p.b * ((1 + p.η + p.ρ) * (p.Λ / p.μ)) * |x 0 (.inr 0) - p.Sstar| /
      (p.ω + p.ε + p.μ) ≤ B * r := by
    rw [hB, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by positivity)) hk.le
  rw [div_mul_eq_mul_div, le_div_iff₀ hg₆]
  nlinarith

-- The infected and recovered classes stay within `C ‖x 0 - x*‖` for `R_c ≤ 1`.
private theorem infected_recovered_le {p : Parameters} (hp : p.IsAdmissible) (hRc : Rc p ≤ 1) :
    ∃ C, 0 ≤ C ∧ ∀ x, IsSolution p x → x 0 ∈ feasibleRegion p → ∀ t, 0 ≤ t →
      (∀ j : Fin 5, x t (.inl j) ≤ C * ‖x 0 - dfe p‖) ∧ x t (.inr 2) ≤ C * ‖x 0 - dfe p‖ := by
  obtain ⟨CE, hCE0, hCE⟩ := exposed_le hp hRc
  have hσ := hp.σ_pos.le; have hθ₁ := hp.θ₁_nonneg; have hθ₂ := hp.θ₂_nonneg
  have hθ₃ := hp.θ₃_nonneg; have hφ₂ := hp.φ₂_mem.1; have hφ₃ := hp.φ₃_mem.1
  have hφ₅ := hp.φ₅_mem.1; have hg₅ := hp.g₅_nonneg; have hαq := hp.αq_nonneg
  have hγh := hp.γh_nonneg; have hγq := hp.γq_nonneg; have hγi := hp.γi_nonneg
  have hγa := hp.γa_nonneg
  have hg₂ := hp.g₂_pos; have hg₃ := hp.g₃_pos; have hg₄ := hp.g₄_pos; have hg₆ := hp.g₆_pos
  have hμ := hp.μ_pos
  have cI : 0 ≤ p.θ₁ * p.σ * CE := by positivity
  have cA : 0 ≤ p.θ₂ * p.σ * CE := by positivity
  have cQ : 0 ≤ (p.θ₃ * p.σ + p.φ₂) * CE := by positivity
  set CI := 1 + p.θ₁ * p.σ * CE / p.g₂ with hCI
  set CA := 1 + p.θ₂ * p.σ * CE / p.g₃ with hCA
  set CQ := 1 + (p.θ₃ * p.σ + p.φ₂) * CE / p.g₄ with hCQ
  have hCI0 : 0 ≤ CI := by positivity
  have hCA0 : 0 ≤ CA := by positivity
  have hCQ0 : 0 ≤ CQ := by positivity
  have cH : 0 ≤ p.g₅ * CI + p.φ₃ * CA + p.αq * CQ := by positivity
  set CH := 1 + (p.g₅ * CI + p.φ₃ * CA + p.αq * CQ) / p.g₆ with hCH
  have hCH0 : 0 ≤ CH := by positivity
  have cR : 0 ≤ (p.γh + p.φ₅) * CH + p.γq * CQ + p.γi * CI + p.γa * CA := by positivity
  set CR := 1 + ((p.γh + p.φ₅) * CH + p.γq * CQ + p.γi * CI + p.γa * CA) / p.μ with hCR
  have hCR0 : 0 ≤ CR := by positivity
  refine ⟨CE + CI + CA + CQ + CH + CR, by positivity, fun x hx h0 t ht => ?_⟩
  have hΩ : ∀ s, 0 ≤ s → x s ∈ feasibleRegion p := fun s hs =>
    mapsTo_feasibleRegion hp (fun u hu => hx u hu.1) h0 s ⟨hs, le_rfl⟩
  have hd : ∀ j s, 0 ≤ s → HasDerivAt (fun u => x u j) (field p (x s) j) s :=
    fun j s hs => hasDerivAt_pi.1 (hx s hs) j
  set r := ‖x 0 - dfe p‖ with hr_def
  have hr : 0 ≤ r := norm_nonneg _
  have hE : ∀ s, 0 ≤ s → x s (.inl 0) ≤ CE * r := hCE x hx h0
  have hI : ∀ s, 0 ≤ s → x s (.inl 1) ≤ CI * r :=
    le_mul_of_relax hp.g₂_pos cI hr (hd (.inl 1)) (fun s hs => by
      have := mul_le_mul_of_nonneg_left (hE s hs) (mul_nonneg hθ₁ hσ)
      simp only [field_inl_one]
      linarith) (abs_infected_le_norm p (x 0) 1)
  have hA : ∀ s, 0 ≤ s → x s (.inl 2) ≤ CA * r :=
    le_mul_of_relax hp.g₃_pos cA hr (hd (.inl 2)) (fun s hs => by
      have := mul_le_mul_of_nonneg_left (hE s hs) (mul_nonneg hθ₂ hσ)
      simp only [field_inl_two]
      linarith) (abs_infected_le_norm p (x 0) 2)
  have hQ : ∀ s, 0 ≤ s → x s (.inl 3) ≤ CQ * r :=
    le_mul_of_relax hp.g₄_pos cQ hr (hd (.inl 3)) (fun s hs => by
      have := mul_le_mul_of_nonneg_left (hE s hs) (add_nonneg (mul_nonneg hθ₃ hσ) hφ₂)
      simp only [field_inl_three]
      linarith) (abs_infected_le_norm p (x 0) 3)
  have hH : ∀ s, 0 ≤ s → x s (.inl 4) ≤ CH * r :=
    le_mul_of_relax hp.g₆_pos cH hr (hd (.inl 4)) (fun s hs => by
      have h1 := mul_le_mul_of_nonneg_left (hI s hs) hg₅
      have h2 := mul_le_mul_of_nonneg_left (hA s hs) hφ₃
      have h3 := mul_le_mul_of_nonneg_left (hQ s hs) hαq
      simp only [field_inl_four]
      linarith) (abs_infected_le_norm p (x 0) 4)
  have hR : ∀ s, 0 ≤ s → x s (.inr 2) ≤ CR * r :=
    le_mul_of_relax hp.μ_pos cR hr (hd (.inr 2)) (fun s hs => by
      have h1 := mul_le_mul_of_nonneg_left (hH s hs) (add_nonneg hγh hφ₅)
      have h2 := mul_le_mul_of_nonneg_left (hQ s hs) hγq
      have h3 := mul_le_mul_of_nonneg_left (hI s hs) hγi
      have h4 := mul_le_mul_of_nonneg_left (hA s hs) hγa
      simp only [field_inr_two]
      linarith) (by
        have := abs_sub_dfe_le p (x 0) (.inr 2)
        rwa [dfe_inr_two, sub_zero] at this)
  have hle : ∀ c, 0 ≤ c → c ≤ CE + CI + CA + CQ + CH + CR → c * r ≤
      (CE + CI + CA + CQ + CH + CR) * r := fun c _ hc => mul_le_mul_of_nonneg_right hc hr
  refine ⟨fun j => ?_, (hR t ht).trans (hle _ hCR0 (by linarith))⟩
  fin_cases j
  · exact (hE t ht).trans (hle _ hCE0 (by linarith))
  · exact (hI t ht).trans (hle _ hCI0 (by linarith))
  · exact (hA t ht).trans (hle _ hCA0 (by linarith))
  · exact (hQ t ht).trans (hle _ hCQ0 (by linarith))
  · exact (hH t ht).trans (hle _ hCH0 (by linarith))

-- The susceptible classes stay within `C ‖x 0 - x*‖` of `(S*, S_q*)` for `R_c ≤ 1`.
private theorem susceptible_abs_le {p : Parameters} (hp : p.IsAdmissible) (hRc : Rc p ≤ 1) :
    ∃ C, 0 ≤ C ∧ ∀ x, IsSolution p x → x 0 ∈ feasibleRegion p → ∀ t, 0 ≤ t →
      |x t (.inr 0) - p.Sstar| ≤ C * ‖x 0 - dfe p‖ ∧
        |x t (.inr 1) - p.Sqstar| ≤ C * ‖x 0 - dfe p‖ := by
  obtain ⟨C₀, hC₀, h₀⟩ := infected_recovered_le hp hRc
  have hμ := hp.μ_pos; have hb := hp.b_nonneg; have hη := hp.η_nonneg; have hρ := hp.ρ_nonneg
  have hω := hp.ω_nonneg; have hε := hp.ε_nonneg
  have hεμ : 0 < p.ε + p.μ := by linarith
  have hΛμ : 0 ≤ p.Λ / p.μ := div_nonneg hp.Λ_pos.le hμ.le
  set CP := 1 + p.ω / (p.ε + p.μ) with hCP
  set cl := p.b * ((1 + p.η + p.ρ) * C₀) * (p.Λ / p.μ) with hcl
  have hcl0 : 0 ≤ cl := by positivity
  set CU := 2 + cl / p.μ with hCU
  have hCP0 : 0 ≤ CP := by positivity
  have hCU0 : 0 ≤ CU := by positivity
  refine ⟨1 + CP + CU, by positivity, fun x hx h0 t ht => ?_⟩
  have hΩ : ∀ s, 0 ≤ s → x s ∈ feasibleRegion p := fun s hs =>
    mapsTo_feasibleRegion hp (fun u hu => hx u hu.1) h0 s ⟨hs, le_rfl⟩
  have hd : ∀ j s, 0 ≤ s → HasDerivAt (fun u => x u j) (field p (x s) j) s :=
    fun j s hs => hasDerivAt_pi.1 (hx s hs) j
  set r := ‖x 0 - dfe p‖ with hr_def
  have hr : 0 ≤ r := norm_nonneg _
  have hS0 : |x 0 (.inr 0) - p.Sstar| ≤ r := by
    have := abs_sub_dfe_le p (x 0) (.inr 0); rwa [dfe_inr_zero] at this
  have hSq0 : |x 0 (.inr 1) - p.Sqstar| ≤ r := by
    have := abs_sub_dfe_le p (x 0) (.inr 1); rwa [dfe_inr_one] at this
  -- `S - S* ≤ r`
  have hP : ∀ s, 0 ≤ s → x s (.inr 0) - p.Sstar ≤ r := by
    intro s hs
    have h1 := susceptible_sub_le hp hx hΩ s hs
    have he : Real.exp (-((p.ω + p.ε + p.μ) * s)) ≤ 1 :=
      Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (by linarith) hs))
    have h2 : |x 0 (.inr 0) - p.Sstar| * Real.exp (-((p.ω + p.ε + p.μ) * s)) ≤
        |x 0 (.inr 0) - p.Sstar| := mul_le_of_le_one_right (abs_nonneg _) he
    linarith
  -- `S_q - S_q* ≤ CP r`
  have hPq : ∀ s, 0 ≤ s → x s (.inr 1) - p.Sqstar ≤ CP * r :=
    le_mul_of_relax (u := fun s => x s (.inr 1) - p.Sqstar) hεμ hω hr
      (fun s hs => (hd (.inr 1) s hs).sub_const _) (fun s hs => by
        have h1 := mul_le_mul_of_nonneg_left (hP s hs) hω
        have h2 := ω_mul_Sstar (p := p)
        simp only [field_inr_one]
        linarith) hSq0
  -- `(S - S*) + (S_q - S_q*) ≥ -CU r`
  have hΛ : p.μ * (p.Sstar + p.Sqstar) = p.Λ := by
    rw [Sstar_add_Sqstar hμ.ne' (by linarith)]
    field_simp
  have hU : ∀ s, 0 ≤ s → -(CU * r) ≤ (x s (.inr 0) - p.Sstar) + (x s (.inr 1) - p.Sqstar) :=
    neg_mul_le_of_relax (u := fun s => (x s (.inr 0) - p.Sstar) + (x s (.inr 1) - p.Sqstar))
      (K := 2) hμ hcl0 hr
      (fun s hs => ((hd (.inr 0) s hs).sub_const _).add ((hd (.inr 1) s hs).sub_const _))
      (fun s hs => by
        obtain ⟨hI, -⟩ := h₀ x hx h0 s hs
        have hn := (hΩ s hs).1
        have hlam0 : 0 ≤ forceOfInfection p (x s) := mul_nonneg hb
          (add_nonneg (add_nonneg (hn (.inl 1)) (mul_nonneg hη (hn (.inl 2))))
            (mul_nonneg hρ (hn (.inl 4))))
        have hlam : forceOfInfection p (x s) ≤ p.b * ((1 + p.η + p.ρ) * C₀) * r := by
          have h2 := mul_le_mul_of_nonneg_left (hI 2) hη
          have h4 := mul_le_mul_of_nonneg_left (hI 4) hρ
          have : x s (.inl 1) + p.η * x s (.inl 2) + p.ρ * x s (.inl 4) ≤
              (1 + p.η + p.ρ) * C₀ * r := by nlinarith [hI 1]
          calc forceOfInfection p (x s) =
                p.b * (x s (.inl 1) + p.η * x s (.inl 2) + p.ρ * x s (.inl 4)) := rfl
            _ ≤ p.b * ((1 + p.η + p.ρ) * C₀ * r) := mul_le_mul_of_nonneg_left this hb
            _ = p.b * ((1 + p.η + p.ρ) * C₀) * r := by ring
        have hlamS : forceOfInfection p (x s) * x s (.inr 0) ≤ cl * r := by
          calc forceOfInfection p (x s) * x s (.inr 0)
              ≤ forceOfInfection p (x s) * (p.Λ / p.μ) :=
                mul_le_mul_of_nonneg_left (le_of_mem_feasibleRegion (hΩ s hs) (.inr 0)) hlam0
            _ ≤ p.b * ((1 + p.η + p.ρ) * C₀) * r * (p.Λ / p.μ) :=
                mul_le_mul_of_nonneg_right hlam hΛμ
            _ = cl * r := by rw [hcl]; ring
        simp only [field_inr_zero, field_inr_one]
        nlinarith) (by
          have := abs_add_le (x 0 (.inr 0) - p.Sstar) (x 0 (.inr 1) - p.Sqstar)
          linarith)
  have hsum : ∀ c, c ≤ 1 + CP + CU → 0 ≤ c → c * r ≤ (1 + CP + CU) * r :=
    fun c hc _ => mul_le_mul_of_nonneg_right hc hr
  have hPt := hP t ht; have hPqt := hPq t ht; have hUt := hU t ht
  have h1 : r ≤ (1 + CP + CU) * r := by
    have := hsum 1 (by linarith) zero_le_one; linarith
  have h2 : CP * r + CU * r ≤ (1 + CP + CU) * r := by nlinarith
  have h3 : CU * r + r ≤ (1 + CP + CU) * r := by nlinarith
  have h4 : CP * r ≤ (1 + CP + CU) * r := by nlinarith
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

-- Lyapunov stability of the disease-free equilibrium in the feasible region for `R_c ≤ 1`,
-- with a linear gain: `‖x t - x*‖ ≤ C ‖x 0 - x*‖`.
theorem exists_norm_sub_dfe_le {p : Parameters} (hp : p.IsAdmissible) (hRc : Rc p ≤ 1) :
    ∃ C, 0 < C ∧ ∀ x, IsSolution p x → x 0 ∈ feasibleRegion p → ∀ t, 0 ≤ t →
      ‖x t - dfe p‖ ≤ C * ‖x 0 - dfe p‖ := by
  obtain ⟨C₁, hC₁, h₁⟩ := infected_recovered_le hp hRc
  obtain ⟨C₂, hC₂, h₂⟩ := susceptible_abs_le hp hRc
  refine ⟨C₁ + C₂ + 1, by positivity, fun x hx h0 t ht => ?_⟩
  have hΩ : x t ∈ feasibleRegion p :=
    mapsTo_feasibleRegion hp (fun u hu => hx u hu.1) h0 t ⟨ht, le_rfl⟩
  have hr := norm_nonneg (x 0 - dfe p)
  have hC1 : C₁ * ‖x 0 - dfe p‖ ≤ (C₁ + C₂ + 1) * ‖x 0 - dfe p‖ :=
    mul_le_mul_of_nonneg_right (by linarith) hr
  have hC2 : C₂ * ‖x 0 - dfe p‖ ≤ (C₁ + C₂ + 1) * ‖x 0 - dfe p‖ :=
    mul_le_mul_of_nonneg_right (by linarith) hr
  obtain ⟨hI, hR⟩ := h₁ x hx h0 t ht
  obtain ⟨hS, hSq⟩ := h₂ x hx h0 t ht
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  rw [Real.norm_eq_abs, Pi.sub_apply]
  rcases j with j | j
  · rw [dfe_inl, sub_zero, abs_of_nonneg (hΩ.1 _)]
    exact (hI j).trans hC1
  · fin_cases j
    · exact hS.trans hC2
    · exact hSq.trans hC2
    · change |x t (.inr 2) - dfe p (.inr 2)| ≤ _
      rw [dfe_inr_two, sub_zero, abs_of_nonneg (hΩ.1 _)]
      exact hR.trans hC1

/-! ### Attraction to the disease-free equilibrium for `R_c ≤ 1` -/

-- A bounded solution of `u' = -a u` on all of `ℝ`, with `a > 0`, vanishes.
private theorem eq_zero_of_hasDerivAt_neg_mul {u : ℝ → ℝ} {a B : ℝ} (ha : 0 < a)
    (hu : ∀ s, HasDerivAt u (-a * u s) s) (hB : ∀ s, |u s| ≤ B) (s₀ : ℝ) : u s₀ = 0 := by
  have hv : ∀ s, HasDerivAt (fun s => u s * Real.exp (a * s)) 0 s := by
    intro s
    have he : HasDerivAt (fun s => Real.exp (a * s)) (Real.exp (a * s) * a) s := by
      simpa using ((hasDerivAt_id s).const_mul a).exp
    exact ((hu s).mul he).congr_deriv (by ring)
  have hconst := is_const_of_deriv_eq_zero (fun s => (hv s).differentiableAt)
    (fun s => (hv s).deriv)
  by_contra hne
  have hpos : 0 < |u s₀| := abs_pos.2 hne
  -- at time `s₀ - T`, `|u| = |u s₀| e^{a T}`
  have hT : ∀ T, |u s₀| * Real.exp (a * T) ≤ B := by
    intro T
    have h2 : u (s₀ - T) = u s₀ * Real.exp (a * T) := by
      calc u (s₀ - T)
          = u (s₀ - T) * Real.exp (a * (s₀ - T)) * Real.exp (-(a * (s₀ - T))) := by
            rw [mul_assoc, ← Real.exp_add]; simp
        _ = u s₀ * Real.exp (a * s₀) * Real.exp (-(a * (s₀ - T))) := by
            rw [hconst (s₀ - T) s₀]
        _ = u s₀ * Real.exp (a * T) := by
            rw [mul_assoc, ← Real.exp_add]; ring_nf
    have := hB (s₀ - T)
    rw [h2, abs_mul, abs_of_pos (Real.exp_pos _)] at this
    exact this
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB s₀)
  have := hT ((B / |u s₀| + 1) / a)
  have hexp := Real.add_one_le_exp (a * ((B / |u s₀| + 1) / a))
  rw [show a * ((B / |u s₀| + 1) / a) = B / |u s₀| + 1 by field_simp] at this hexp
  have h3 : |u s₀| * (B / |u s₀| + 1 + 1) ≤ |u s₀| * Real.exp (B / |u s₀| + 1) :=
    mul_le_mul_of_nonneg_left hexp hpos.le
  have h4 : |u s₀| * (B / |u s₀| + 1 + 1) = B + 2 * |u s₀| := by field_simp; ring
  linarith

-- An entire solution in the feasible region, with `S ≤ S*`, along which the rate of the
-- Lyapunov function vanishes, is the disease-free equilibrium (`R_c ≤ 1`).
private theorem entire_eq_dfe {p : Parameters} (hp : p.IsAdmissible) (hRc : Rc p ≤ 1)
    {φ : ℝ → Fin 5 ⊕ Fin 3 → ℝ} (hφ : ∀ s, HasDerivAt φ (field p (φ s)) s)
    (hΩ : ∀ s, φ s ∈ feasibleRegion p) (hS : ∀ s, φ s (.inr 0) ≤ p.Sstar)
    (hL : ∀ s, p.g₁ * p.g₆ * (Rc p - 1) * φ s (.inl 0) +
      p.g₆ * p.b * (φ s (.inr 0) - p.Sstar) *
        (φ s (.inl 1) + p.η * φ s (.inl 2) + p.ρ * φ s (.inl 4)) = 0) :
    φ 0 = dfe p := by
  have hd : ∀ j s, HasDerivAt (fun u => φ u j) (field p (φ s) j) s :=
    fun j s => hasDerivAt_pi.1 (hφ s) j
  have hn : ∀ s j, 0 ≤ φ s j := fun s => (hΩ s).1
  have hle : ∀ s j, φ s j ≤ p.Λ / p.μ := fun s => le_of_mem_feasibleRegion (hΩ s)
  have hbnd : ∀ s j, |φ s j| ≤ p.Λ / p.μ := fun s j => by
    rw [abs_of_nonneg (hn s j)]; exact hle s j
  have hμ := hp.μ_pos
  have hεωμ : p.ε + p.ω + p.μ ≠ 0 := by linarith [hp.ε_nonneg, hp.ω_nonneg]
  have hSS := Sstar_add_Sqstar hμ.ne' hεωμ
  have hS0 := hp.Sstar_pos; have hSq0 := hp.Sqstar_nonneg
  -- no force of infection
  have hlam : ∀ s, forceOfInfection p (φ s) = 0 := by
    intro s
    by_contra hne
    set J := φ s (.inl 1) + p.η * φ s (.inl 2) + p.ρ * φ s (.inl 4) with hJ
    have hJ0 : 0 ≤ J := add_nonneg (add_nonneg (hn s _) (mul_nonneg hp.η_nonneg (hn s _)))
      (mul_nonneg hp.ρ_nonneg (hn s _))
    have hbJ : 0 < p.b * J := lt_of_le_of_ne (mul_nonneg hp.b_nonneg hJ0) (Ne.symm hne)
    have h1 : p.g₁ * p.g₆ * (Rc p - 1) * φ s (.inl 0) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
        (mul_pos hp.g₁_pos hp.g₆_pos).le (by linarith)) (hn s _)
    have h2 : p.g₆ * (p.b * J) * (φ s (.inr 0) - p.Sstar) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_pos hp.g₆_pos hbJ).le (by linarith [hS s])
    have h3 : p.g₆ * (p.b * J) * (φ s (.inr 0) - p.Sstar) = 0 := by
      have := hL s
      have heq : p.g₆ * p.b * (φ s (.inr 0) - p.Sstar) * J =
          p.g₆ * (p.b * J) * (φ s (.inr 0) - p.Sstar) := by ring
      linarith
    have hSeq : φ s (.inr 0) = p.Sstar := by
      rcases mul_eq_zero.1 h3 with h | h
      · exact absurd h (mul_pos hp.g₆_pos hbJ).ne'
      · linarith
    have hmax : IsLocalMax (fun u => φ u (.inr 0)) s :=
      Filter.Eventually.of_forall fun u => by simp only [hSeq]; exact hS u
    have hderiv := hmax.hasDerivAt_eq_zero (hd (.inr 0) s)
    have hSq : φ s (.inr 1) ≤ p.Sqstar := by
      have := susceptible_add_le hp (hΩ s); linarith
    have hΛ := Λ_eq hμ.ne' hεωμ
    have hpos : 0 < forceOfInfection p (φ s) * φ s (.inr 0) := by
      rw [hSeq]; exact mul_pos hbJ hS0
    have hε := mul_le_mul_of_nonneg_left hSq hp.ε_nonneg
    simp only [field_inr_zero] at hderiv
    rw [hSeq] at hderiv hpos
    linarith
  -- the infected and recovered classes vanish
  have hE : ∀ s, φ s (.inl 0) = 0 := eq_zero_of_hasDerivAt_neg_mul hp.g₁_pos
    (fun s => (hd (.inl 0) s).congr_deriv (by simp only [field_inl_zero, hlam s]; ring))
    (fun s => hbnd s _)
  have hI : ∀ s, φ s (.inl 1) = 0 := eq_zero_of_hasDerivAt_neg_mul hp.g₂_pos
    (fun s => (hd (.inl 1) s).congr_deriv (by simp only [field_inl_one, hE s]; ring))
    (fun s => hbnd s _)
  have hA : ∀ s, φ s (.inl 2) = 0 := eq_zero_of_hasDerivAt_neg_mul hp.g₃_pos
    (fun s => (hd (.inl 2) s).congr_deriv (by simp only [field_inl_two, hE s]; ring))
    (fun s => hbnd s _)
  have hQ : ∀ s, φ s (.inl 3) = 0 := eq_zero_of_hasDerivAt_neg_mul hp.g₄_pos
    (fun s => (hd (.inl 3) s).congr_deriv (by simp only [field_inl_three, hE s]; ring))
    (fun s => hbnd s _)
  have hH : ∀ s, φ s (.inl 4) = 0 := eq_zero_of_hasDerivAt_neg_mul hp.g₆_pos
    (fun s => (hd (.inl 4) s).congr_deriv (by
      simp only [field_inl_four, hI s, hA s, hQ s]; ring))
    (fun s => hbnd s _)
  have hR : ∀ s, φ s (.inr 2) = 0 := eq_zero_of_hasDerivAt_neg_mul hμ
    (fun s => (hd (.inr 2) s).congr_deriv (by
      simp only [field_inr_two, hH s, hQ s, hI s, hA s]; ring))
    (fun s => hbnd s _)
  -- the susceptible classes are at their disease-free levels
  have hSle : p.Sstar ≤ p.Λ / p.μ := by linarith
  have hSqle : p.Sqstar ≤ p.Λ / p.μ := by linarith
  have hU : ∀ s, (φ s (.inr 0) - p.Sstar) + (φ s (.inr 1) - p.Sqstar) = 0 :=
    eq_zero_of_hasDerivAt_neg_mul (B := 2 * (p.Λ / p.μ)) hμ
      (fun s => (((hd (.inr 0) s).sub_const _).add ((hd (.inr 1) s).sub_const _)).congr_deriv
        (by
          simp only [field_inr_zero, field_inr_one, hlam s]
          have : p.μ * (p.Sstar + p.Sqstar) = p.Λ := by rw [hSS]; field_simp
          linear_combination -this))
      (fun s => by
        have := hn s (.inr 0); have := hn s (.inr 1); have := hle s (.inr 0)
        have := hle s (.inr 1)
        rw [abs_le]; constructor <;> linarith)
  have hV : ∀ s, φ s (.inr 1) - p.Sqstar = 0 :=
    eq_zero_of_hasDerivAt_neg_mul (B := p.Λ / p.μ) (a := p.ω + p.ε + p.μ)
      (by linarith [hp.ω_nonneg, hp.ε_nonneg])
      (fun s => ((hd (.inr 1) s).sub_const _).congr_deriv (by
        simp only [field_inr_one]
        have h1 := ω_mul_Sstar (p := p)
        have h2 := hU s
        linear_combination h1 + p.ω * h2))
      (fun s => by
        have := hn s (.inr 1); have := hle s (.inr 1)
        rw [abs_le]; constructor <;> linarith)
  funext j
  rcases j with j | j
  · rw [dfe_inl]
    fin_cases j
    · exact hE 0
    · exact hI 0
    · exact hA 0
    · exact hQ 0
    · exact hH 0
  · fin_cases j
    · change φ 0 (.inr 0) = dfe p (.inr 0)
      rw [dfe_inr_zero]; linarith [hU 0, hV 0]
    · change φ 0 (.inr 1) = dfe p (.inr 1)
      rw [dfe_inr_one]; linarith [hV 0]
    · change φ 0 (.inr 2) = dfe p (.inr 2)
      rw [dfe_inr_two]; exact hR 0

-- Every solution that starts in the feasible region tends to the disease-free equilibrium when
-- `R_c ≤ 1`: its ω-limit set is invariant
-- (`MathlibExt.Analysis.ODE.isInvariant_setOf_mapClusterPt`) and lies where `S ≤ S*` and the
-- Lyapunov function is constant, so it is the equilibrium (`entire_eq_dfe`).
theorem tendsto_dfe {p : Parameters} (hp : p.IsAdmissible) (hRc : Rc p ≤ 1)
    {x : ℝ → Fin 5 ⊕ Fin 3 → ℝ} (hx : IsSolution p x) (h0 : x 0 ∈ feasibleRegion p) :
    Tendsto x atTop (𝓝 (dfe p)) := by
  have hΩ : ∀ t, 0 ≤ t → x t ∈ feasibleRegion p := fun t ht =>
    mapsTo_feasibleRegion hp (fun u hu => hx u hu.1) h0 t ⟨ht, le_rfl⟩
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_feasibleRegion p
  have hK := isCompact_feasibleRegion p
  have hinv : MathlibExt.Analysis.ODE.IsForwardInvariant (field p) (feasibleRegion p) := by
    intro y hy
    obtain ⟨φ, hφ0, hφ, hφΩ⟩ := exists_solution hp hy
    exact ⟨φ, fun t ht => (hφ t ht).hasDerivWithinAt, hφ0, hφΩ⟩
  have hγ : IsIntegralCurveOn x (fun _ => field p) (Ici 0) := fun t ht =>
    (hx t ht).hasDerivWithinAt
  have hInv := MathlibExt.Analysis.ODE.isInvariant_setOf_mapClusterPt hK hL hinv hγ hΩ
  have hk : 0 < p.ω + p.ε + p.μ := by linarith [hp.ω_nonneg, hp.ε_nonneg, hp.μ_pos]
  have hexp : Tendsto (fun t => Real.exp (-((p.ω + p.ε + p.μ) * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hk)
  -- the Lyapunov function converges along `x`
  set c := p.g₆ * p.b * ((1 + p.η + p.ρ) * (p.Λ / p.μ)) * |x 0 (.inr 0) - p.Sstar| /
    (p.ω + p.ε + p.μ) with hc
  have hc0 : 0 ≤ c := by
    have := hp.g₆_pos; have := hp.b_nonneg; have := hp.η_nonneg; have := hp.ρ_nonneg
    have := div_nonneg hp.Λ_pos.le hp.μ_pos.le; have := abs_nonneg (x 0 (.inr 0) - p.Sstar)
    positivity
  have hanti := antitoneOn_lyapunov hp hRc hx hΩ
  set h : ℝ → ℝ := fun t => lyapunov p (x (max t 0)) +
    c * Real.exp (-((p.ω + p.ε + p.μ) * max t 0)) with hh
  have hh_anti : Antitone h := fun a b hab =>
    hanti (mem_Ici.2 (le_max_right _ _)) (mem_Ici.2 (le_max_right _ _)) (max_le_max hab le_rfl)
  have hLnn : ∀ y ∈ feasibleRegion p, 0 ≤ lyapunov p y := by
    intro y hy
    have ha₂ : 0 ≤ p.a₂ := by
      unfold Parameters.a₂; have := hp.g₅_nonneg; have := hp.ρ_nonneg; have := hp.g₂_pos
      have := hp.b_nonneg; have := hp.Sstar_pos; have := hp.g₆_pos; positivity
    have ha₃ : 0 ≤ p.a₃ := by
      unfold Parameters.a₃; have := hp.η_nonneg; have := hp.ρ_nonneg; have := hp.φ₃_mem.1
      have := hp.g₃_pos; have := hp.b_nonneg; have := hp.Sstar_pos; have := hp.g₆_pos
      positivity
    have ha₄ : 0 ≤ p.a₄ := by
      unfold Parameters.a₄; have := hp.ρ_nonneg; have := hp.αq_nonneg; have := hp.g₄_pos
      have := hp.b_nonneg; have := hp.Sstar_pos; positivity
    have ha₅ : 0 ≤ p.a₅ := by
      unfold Parameters.a₅; have := hp.ρ_nonneg; have := hp.b_nonneg; have := hp.Sstar_pos
      positivity
    have := mul_nonneg hp.g₆_pos.le (hy.1 (.inl 0)); have := mul_nonneg ha₂ (hy.1 (.inl 1))
    have := mul_nonneg ha₃ (hy.1 (.inl 2)); have := mul_nonneg ha₄ (hy.1 (.inl 3))
    have := mul_nonneg ha₅ (hy.1 (.inl 4))
    simp only [lyapunov]
    linarith
  have hh_bdd : BddBelow (range h) := ⟨0, by
    rintro _ ⟨t, rfl⟩
    have := hLnn _ (hΩ (max t 0) (le_max_right _ _))
    have := mul_nonneg hc0 (Real.exp_pos (-((p.ω + p.ε + p.μ) * max t 0))).le
    simp only [hh]
    linarith⟩
  have hh_lim := tendsto_atTop_ciInf hh_anti hh_bdd
  set ℓ := ⨅ i, h i with hℓ
  have hLlim : Tendsto (fun t => lyapunov p (x t)) atTop (𝓝 ℓ) := by
    have h1 : Tendsto (fun t => c * Real.exp (-((p.ω + p.ε + p.μ) * t))) atTop (𝓝 0) := by
      simpa using hexp.const_mul c
    have h2 := hh_lim.sub h1
    rw [sub_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    simp only [hh, max_eq_left ht]
    ring
  -- the ω-limit points lie in the feasible region, have `S ≤ S*`, and `L = ℓ`
  have hωΩ : ∀ y, MapClusterPt y atTop x → y ∈ feasibleRegion p := fun y hy =>
    MathlibExt.Analysis.ODE.mem_of_mapClusterPt_of_eventually_mem hy hK.isClosed
      ((eventually_ge_atTop 0).mono hΩ)
  have hωS : ∀ y, MapClusterPt y atTop x → y (.inr 0) ≤ p.Sstar := by
    intro y hy
    refine _root_.le_of_forall_pos_le_add fun η hη => ?_
    have hlim : Tendsto (fun t => |x 0 (.inr 0) - p.Sstar| *
        Real.exp (-((p.ω + p.ε + p.μ) * t))) atTop (𝓝 0) := by
      simpa using hexp.const_mul (|x 0 (.inr 0) - p.Sstar|)
    have hev : ∀ᶠ t in atTop, x t ∈ {z : Fin 5 ⊕ Fin 3 → ℝ | z (.inr 0) ≤ p.Sstar + η} := by
      filter_upwards [hlim.eventually (eventually_le_nhds hη), eventually_ge_atTop 0]
        with t h1 h2
      have := susceptible_sub_le hp hx hΩ t h2
      change x t (.inr 0) ≤ p.Sstar + η
      linarith
    exact MathlibExt.Analysis.ODE.mem_of_mapClusterPt_of_eventually_mem hy
      (isClosed_le (continuous_apply _) continuous_const) hev
  have hcont : Continuous (lyapunov p) := by unfold lyapunov; fun_prop
  have hωL : ∀ y, MapClusterPt y atTop x → lyapunov p y = ℓ := by
    intro y hy
    have hy' := MapClusterPt.continuousAt_comp hcont.continuousAt hy
    refine le_antisymm (_root_.le_of_forall_pos_le_add fun η hη => ?_)
      (_root_.le_of_forall_pos_le_add fun η hη => ?_)
    · exact MathlibExt.Analysis.ODE.mem_of_mapClusterPt_of_eventually_mem hy'
        (isClosed_le continuous_id continuous_const)
        (hLlim.eventually (eventually_le_nhds (by linarith : ℓ < ℓ + η)))
    · have := MathlibExt.Analysis.ODE.mem_of_mapClusterPt_of_eventually_mem hy'
        (isClosed_le continuous_const continuous_id)
        (hLlim.eventually (eventually_ge_nhds (by linarith : ℓ - η < ℓ)))
      have h' : ℓ - η ≤ lyapunov p y := this
      linarith
  -- so the ω-limit set is the disease-free equilibrium
  have hsub : {y | MapClusterPt y atTop x} ⊆ {dfe p} := by
    intro y hy
    obtain ⟨φ, hφ, hφ0, hφω⟩ := hInv y hy
    have hφL : ∀ s, p.g₁ * p.g₆ * (Rc p - 1) * φ s (.inl 0) +
        p.g₆ * p.b * (φ s (.inr 0) - p.Sstar) *
          (φ s (.inl 1) + p.η * φ s (.inl 2) + p.ρ * φ s (.inl 4)) = 0 := by
      intro s
      have hconst : (fun u => lyapunov p (φ u)) = fun _ => ℓ :=
        funext fun u => hωL _ (hφω u)
      have h1 := hasDerivAt_lyapunov hp (hφ s)
      rw [hconst] at h1
      exact h1.unique (hasDerivAt_const s ℓ)
    have := entire_eq_dfe hp hRc hφ (fun s => hωΩ _ (hφω s)) (fun s => hωS _ (hφω s)) hφL
    rw [mem_singleton_iff, ← hφ0, this]
  rw [tendsto_nhds]
  intro U hU hdU
  exact MathlibExt.Analysis.ODE.eventually_mem_of_setOf_mapClusterPt_subset hK hΩ hsub hU
    (singleton_subset_iff.2 hdU)

/-! ### Instability of the disease-free equilibrium for `R_c > 1` -/

-- Weights of a supersolution for the infected subsystem, at a growth rate `s ≥ 0`.
private noncomputable def wH (p : Parameters) (s : ℝ) : ℝ := p.b * p.ρ * p.Sstar / (s + p.g₆)
private noncomputable def wQ (p : Parameters) (s : ℝ) : ℝ := p.αq * wH p s / (s + p.g₄)
private noncomputable def wI (p : Parameters) (s : ℝ) : ℝ :=
  (p.b * p.Sstar + p.g₅ * wH p s) / (s + p.g₂)
private noncomputable def wA (p : Parameters) (s : ℝ) : ℝ :=
  (p.b * p.η * p.Sstar + p.φ₃ * wH p s) / (s + p.g₃)
private noncomputable def gain (p : Parameters) (s : ℝ) : ℝ :=
  p.θ₁ * p.σ * wI p s + p.θ₂ * p.σ * wA p s + (p.θ₃ * p.σ + p.φ₂) * wQ p s

-- At `s = 0` the gain is `g₁ R_c`.
private theorem gain_zero {p : Parameters} (hp : p.IsAdmissible) : gain p 0 = p.g₁ * Rc p := by
  have h1 := hp.g₁_pos.ne'; have h2 := hp.g₂_pos.ne'; have h3 := hp.g₃_pos.ne'
  have h4 := hp.g₄_pos.ne'; have h6 := hp.g₆_pos.ne'
  simp only [gain, wI, wA, wQ, wH, Rc, zero_add]
  field_simp
  ring

-- For `R_c > 1` some growth rate `s > 0` has `s + g₁ ≤ gain s`.
private theorem exists_gain {p : Parameters} (hp : p.IsAdmissible) (hRc : 1 < Rc p) :
    ∃ s, 0 < s ∧ s + p.g₁ ≤ gain p s := by
  have hden : ∀ g : ℝ, 0 < g → ContinuousAt (fun s : ℝ => s + g) 0 ∧ (0 : ℝ) + g ≠ 0 :=
    fun g hg => ⟨continuousAt_id.add continuousAt_const, by simpa using hg.ne'⟩
  have cH : ContinuousAt (wH p) 0 :=
    continuousAt_const.div (hden _ hp.g₆_pos).1 (hden _ hp.g₆_pos).2
  have cQ : ContinuousAt (wQ p) 0 :=
    (continuousAt_const.mul cH).div (hden _ hp.g₄_pos).1 (hden _ hp.g₄_pos).2
  have cI : ContinuousAt (wI p) 0 :=
    (continuousAt_const.add (continuousAt_const.mul cH)).div (hden _ hp.g₂_pos).1
      (hden _ hp.g₂_pos).2
  have cA : ContinuousAt (wA p) 0 :=
    (continuousAt_const.add (continuousAt_const.mul cH)).div (hden _ hp.g₃_pos).1
      (hden _ hp.g₃_pos).2
  have cG : ContinuousAt (fun s => gain p s - s - p.g₁) 0 :=
    ((((continuousAt_const.mul cI).add (continuousAt_const.mul cA)).add
      (continuousAt_const.mul cQ)).sub continuousAt_id).sub continuousAt_const
  have hpos : 0 < gain p 0 - 0 - p.g₁ := by
    rw [gain_zero hp]
    nlinarith [hp.g₁_pos]
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (cG.eventually (lt_mem_nhds hpos))
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  have := hball (y := δ / 2) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; linarith)
  linarith

-- The weighted infected population `W = E + w_I I + w_A A + w_Q Q + w_H H`.
private noncomputable def weighted (p : Parameters) (s : ℝ) (y : Fin 5 ⊕ Fin 3 → ℝ) : ℝ :=
  y (.inl 0) + wI p s * y (.inl 1) + wA p s * y (.inl 2) + wQ p s * y (.inl 3) +
    wH p s * y (.inl 4)

-- Its rate along the field: `W' = s W + (gain s - g₁ - s) E + λ (S - S*)`.
private theorem weighted_rate {p : Parameters} (hp : p.IsAdmissible) {s : ℝ} (hs : 0 ≤ s)
    (y : Fin 5 ⊕ Fin 3 → ℝ) :
    field p y (.inl 0) + wI p s * field p y (.inl 1) + wA p s * field p y (.inl 2) +
        wQ p s * field p y (.inl 3) + wH p s * field p y (.inl 4) =
      s * weighted p s y + (gain p s - p.g₁ - s) * y (.inl 0) +
        forceOfInfection p y * (y (.inr 0) - p.Sstar) := by
  have h2 : s + p.g₂ ≠ 0 := by linarith [hp.g₂_pos]
  have h3 : s + p.g₃ ≠ 0 := by linarith [hp.g₃_pos]
  have h4 : s + p.g₄ ≠ 0 := by linarith [hp.g₄_pos]
  have h6 : s + p.g₆ ≠ 0 := by linarith [hp.g₆_pos]
  simp only [field_inl_zero, field_inl_one, field_inl_two, field_inl_three, field_inl_four,
    weighted, gain, wI, wA, wQ, wH, forceOfInfection]
  field_simp
  ring

-- For `R_c > 1` the disease-free equilibrium is unstable in the feasible region: for some
-- `ε > 0`, arbitrarily close to it there are states of the feasible region from which every
-- solution reaches distance at least `ε`.
theorem unstable_of_one_lt_Rc {p : Parameters} (hp : p.IsAdmissible) (hRc : 1 < Rc p) :
    ∃ ε > 0, ∀ δ > 0, ∃ x₀ ∈ feasibleRegion p, ‖x₀ - dfe p‖ < δ ∧
      ∀ x, IsSolution p x → x 0 = x₀ → ∃ t, 0 ≤ t ∧ ε ≤ ‖x t - dfe p‖ := by
  obtain ⟨s, hs, hgain⟩ := exists_gain hp hRc
  have hS := hp.Sstar_pos; have hb := hp.b_nonneg
  have hg₂ := hp.g₂_pos; have hg₃ := hp.g₃_pos; have hg₄ := hp.g₄_pos; have hg₆ := hp.g₆_pos
  have hwH : 0 ≤ wH p s := by
    unfold wH; have := hp.ρ_nonneg; have : 0 < s + p.g₆ := by linarith
    positivity
  have hwQ : 0 ≤ wQ p s := by
    unfold wQ; have := hp.αq_nonneg; have : 0 < s + p.g₄ := by linarith
    positivity
  have hwI : 0 ≤ wI p s := by
    unfold wI; have := hp.g₅_nonneg; have : 0 < s + p.g₂ := by linarith
    positivity
  have hwA : 0 ≤ wA p s := by
    unfold wA; have := hp.φ₃_mem.1; have := hp.η_nonneg; have : 0 < s + p.g₃ := by linarith
    positivity
  -- `b S* ≤ (s + g₂) w_I`, `b η S* ≤ (s + g₃) w_A`, `b ρ S* = (s + g₆) w_H`
  have hfI : p.b * p.Sstar ≤ (s + p.g₂) * wI p s := by
    have : (s + p.g₂) * wI p s = p.b * p.Sstar + p.g₅ * wH p s := by
      unfold wI; field_simp
    rw [this]; linarith [mul_nonneg hp.g₅_nonneg hwH]
  have hfA : p.b * p.η * p.Sstar ≤ (s + p.g₃) * wA p s := by
    have : (s + p.g₃) * wA p s = p.b * p.η * p.Sstar + p.φ₃ * wH p s := by
      unfold wA; field_simp
    rw [this]; linarith [mul_nonneg hp.φ₃_mem.1 hwH]
  have hfH : p.b * p.ρ * p.Sstar = (s + p.g₆) * wH p s := by
    unfold wH; field_simp
  set C := (s + p.g₂) + (s + p.g₃) + (s + p.g₆) with hC
  have hC0 : 0 < C := by positivity
  -- `λ S* ≤ C W` on the feasible region
  have hlamW : ∀ y ∈ feasibleRegion p, forceOfInfection p y * p.Sstar ≤ C * weighted p s y := by
    intro y hy
    have h1 := hy.1 (.inl 1); have h2 := hy.1 (.inl 2); have h4 := hy.1 (.inl 4)
    have hI := mul_le_mul_of_nonneg_right hfI h1
    have hA := mul_le_mul_of_nonneg_right hfA h2
    have hH := mul_le_mul_of_nonneg_right hfH.le h4
    have e1 : (s + p.g₂) * wI p s * y (.inl 1) ≤ C * (wI p s * y (.inl 1)) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hwI h1)
    have e2 : (s + p.g₃) * wA p s * y (.inl 2) ≤ C * (wA p s * y (.inl 2)) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hwA h2)
    have e3 : (s + p.g₆) * wH p s * y (.inl 4) ≤ C * (wH p s * y (.inl 4)) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hwH h4)
    have e4 := mul_nonneg hC0.le (hy.1 (.inl 0))
    have e5 := mul_nonneg hC0.le (mul_nonneg hwQ (hy.1 (.inl 3)))
    have heq : forceOfInfection p y * p.Sstar = p.b * p.Sstar * y (.inl 1) +
        p.b * p.η * p.Sstar * y (.inl 2) + p.b * p.ρ * p.Sstar * y (.inl 4) := by
      unfold forceOfInfection; ring
    have heq2 : C * weighted p s y = C * y (.inl 0) + C * (wI p s * y (.inl 1)) +
        C * (wA p s * y (.inl 2)) + C * (wQ p s * y (.inl 3)) + C * (wH p s * y (.inl 4)) := by
      unfold weighted; ring
    linarith
  set ε := s * p.Sstar / (2 * C) with hε
  have hε0 : 0 < ε := by positivity
  refine ⟨ε, hε0, fun δ hδ => ?_⟩
  set d := min (δ / 2) p.Sstar with hd_def
  have hd : 0 < d := lt_min (half_pos hδ) hS
  have hdS : d ≤ p.Sstar := min_le_right _ _
  set x₀ : Fin 5 ⊕ Fin 3 → ℝ := Sum.elim ![d, 0, 0, 0, 0] ![p.Sstar - d, p.Sqstar, 0] with hx₀
  have hSS := Sstar_add_Sqstar hp.μ_pos.ne'
    (by linarith [hp.ε_nonneg, hp.ω_nonneg, hp.μ_pos] : p.ε + p.ω + p.μ ≠ 0)
  have hx₀Ω : x₀ ∈ feasibleRegion p := by
    refine ⟨fun j => ?_, ?_⟩
    · rcases j with j | j <;> fin_cases j <;> simp [hx₀, hd.le, hdS, hp.Sqstar_nonneg]
    · simp [hx₀, Fintype.sum_sum_type, Fin.sum_univ_five, Fin.sum_univ_three]
      linarith
  have hx₀d : ‖x₀ - dfe p‖ ≤ d := by
    rw [pi_norm_le_iff_of_nonneg hd.le]
    intro j
    rw [Real.norm_eq_abs, Pi.sub_apply]
    rcases j with j | j <;> fin_cases j <;> simp [hx₀, dfe, abs_of_pos hd, hd.le]
  refine ⟨x₀, hx₀Ω, hx₀d.trans_lt (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)), ?_⟩
  intro x hx hx0
  by_contra hcon
  push Not at hcon
  have hΩ : ∀ t, 0 ≤ t → x t ∈ feasibleRegion p := fun t ht =>
    mapsTo_feasibleRegion hp (fun u hu => hx u hu.1) (hx0 ▸ hx₀Ω) t ⟨ht, le_rfl⟩
  -- `W e^{-s t / 2}` is nondecreasing
  have hgrow : ∀ t, 0 ≤ t → d ≤ weighted p s (x t) * Real.exp (-(s / 2 * t)) := by
    intro t ht
    have hd' : ∀ u ∈ Icc 0 t, HasDerivAt (fun u => -(weighted p s (x u) *
        Real.exp (-(s / 2 * u))))
        (-((s * weighted p s (x u) + (gain p s - p.g₁ - s) * x u (.inl 0) +
          forceOfInfection p (x u) * (x u (.inr 0) - p.Sstar)) * Real.exp (-(s / 2 * u)) +
          weighted p s (x u) * (Real.exp (-(s / 2 * u)) * (-(s / 2))))) u := by
      intro u hu
      have hc : ∀ j, HasDerivAt (fun v => x v j) (field p (x u) j) u :=
        fun j => hasDerivAt_pi.1 (hx u hu.1) j
      have hW : HasDerivAt (fun v => weighted p s (x v))
          (s * weighted p s (x u) + (gain p s - p.g₁ - s) * x u (.inl 0) +
            forceOfInfection p (x u) * (x u (.inr 0) - p.Sstar)) u := by
        rw [← weighted_rate hp hs.le]
        exact ((((hc (.inl 0)).add ((hc (.inl 1)).const_mul _)).add
          ((hc (.inl 2)).const_mul _)).add ((hc (.inl 3)).const_mul _)).add
          ((hc (.inl 4)).const_mul _)
      have he : HasDerivAt (fun v => Real.exp (-(s / 2 * v)))
          (Real.exp (-(s / 2 * u)) * (-(s / 2))) u := by
        simpa using (((hasDerivAt_id u).const_mul (s / 2)).neg).exp
      exact (hW.mul he).neg
    have hle := le_initial_of_hasDerivAt hd' (fun u hu => by
      have hyΩ := hΩ u hu.1
      have hdist : |x u (.inr 0) - p.Sstar| < ε := by
        have := abs_sub_dfe_le p (x u) (.inr 0)
        rw [dfe_inr_zero] at this
        exact this.trans_lt (hcon u hu.1)
      have hlam0 : 0 ≤ forceOfInfection p (x u) := mul_nonneg hb (add_nonneg (add_nonneg
        (hyΩ.1 _) (mul_nonneg hp.η_nonneg (hyΩ.1 _))) (mul_nonneg hp.ρ_nonneg (hyΩ.1 _)))
      have hW0 : 0 ≤ weighted p s (x u) := by
        have := hyΩ.1 (.inl 0); have := mul_nonneg hwI (hyΩ.1 (.inl 1))
        have := mul_nonneg hwA (hyΩ.1 (.inl 2)); have := mul_nonneg hwQ (hyΩ.1 (.inl 3))
        have := mul_nonneg hwH (hyΩ.1 (.inl 4))
        unfold weighted; linarith
      -- `λ |S - S*| ≤ (s / 2) W`
      have hkey : forceOfInfection p (x u) * |x u (.inr 0) - p.Sstar| ≤ s / 2 *
          weighted p s (x u) := by
        have h1 : forceOfInfection p (x u) * |x u (.inr 0) - p.Sstar| ≤
            forceOfInfection p (x u) * ε := mul_le_mul_of_nonneg_left hdist.le hlam0
        have h2 : forceOfInfection p (x u) * ε =
            s / (2 * C) * (forceOfInfection p (x u) * p.Sstar) := by rw [hε]; ring
        have h3 : s / (2 * C) * (forceOfInfection p (x u) * p.Sstar) ≤
            s / (2 * C) * (C * weighted p s (x u)) :=
          mul_le_mul_of_nonneg_left (hlamW _ hyΩ) (by positivity)
        have h4 : s / (2 * C) * (C * weighted p s (x u)) = s / 2 * weighted p s (x u) := by
          field_simp
        linarith
      have hneg : -(forceOfInfection p (x u) * |x u (.inr 0) - p.Sstar|) ≤
          forceOfInfection p (x u) * (x u (.inr 0) - p.Sstar) := by
        have := neg_abs_le (x u (.inr 0) - p.Sstar)
        nlinarith
      have hE := mul_nonneg (by linarith : 0 ≤ gain p s - p.g₁ - s) (hyΩ.1 (.inl 0))
      have hexp := Real.exp_pos (-(s / 2 * u))
      have : 0 ≤ (s * weighted p s (x u) + (gain p s - p.g₁ - s) * x u (.inl 0) +
          forceOfInfection p (x u) * (x u (.inr 0) - p.Sstar)) +
          weighted p s (x u) * (-(s / 2)) := by linarith
      nlinarith) t ⟨ht, le_rfl⟩
    have hW0 : weighted p s (x 0) = d := by
      rw [hx0]; simp [weighted, hx₀]
    simp only [mul_zero, neg_zero, Real.exp_zero, mul_one, hW0] at hle
    linarith
  -- but `W` is bounded on the feasible region
  set Wmax := (1 + wI p s + wA p s + wQ p s + wH p s) * (p.Λ / p.μ) with hWmax
  have hbound : ∀ t, 0 ≤ t → weighted p s (x t) ≤ Wmax := by
    intro t ht
    have hy := hΩ t ht
    have h0 := le_of_mem_feasibleRegion hy (.inl 0)
    have h1 := mul_le_mul_of_nonneg_left (le_of_mem_feasibleRegion hy (.inl 1)) hwI
    have h2 := mul_le_mul_of_nonneg_left (le_of_mem_feasibleRegion hy (.inl 2)) hwA
    have h3 := mul_le_mul_of_nonneg_left (le_of_mem_feasibleRegion hy (.inl 3)) hwQ
    have h4 := mul_le_mul_of_nonneg_left (le_of_mem_feasibleRegion hy (.inl 4)) hwH
    simp only [weighted, hWmax]
    linarith
  have hΛμ : 0 ≤ p.Λ / p.μ := div_nonneg hp.Λ_pos.le hp.μ_pos.le
  have hWmax0 : 0 ≤ Wmax := by positivity
  set T := 2 * Wmax / (s * d) with hT
  have hT0 : 0 ≤ T := by positivity
  have h1 := hgrow T hT0
  have h2 := hbound T hT0
  have h3 : d * Real.exp (s / 2 * T) ≤ weighted p s (x T) := by
    have hm := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (s / 2 * T)).le
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hm
    exact hm
  have h4 := Real.add_one_le_exp (s / 2 * T)
  have h5 : d * (s / 2 * T + 1) = Wmax + d := by rw [hT]; field_simp
  nlinarith [mul_le_mul_of_nonneg_left h4 hd.le]

/-! ### The main theorem -/

/-- **Control reproduction number and threshold dynamics of the SEIAQHR model with five
interventions** (Abidemi, Zainuddin and Aziz 2021, Theorem 1, Lemma 3, Remark 1 and Theorem 3).
Let `p` be admissible (`Parameters.IsAdmissible`: `Λ, β, σ, μ > 0`, the other rates `≥ 0`,
`θ₁, θ₂ ≥ 0` with `θ₁ + θ₂ ≤ 1`, `0 ≤ η, ρ < 1`, controls `φ₁, …, φ₅ ∈ [0, 1]`). States list
`(E, I, A, Q, H)` and then `(S, S_q, R)` (`field`) and carry the sup norm; a solution is a map
`x : ℝ → Fin 5 ⊕ Fin 3 → ℝ` with two-sided derivative `field p (x t)` at every `t ≥ 0`
(`IsSolution`). Write `x* = dfe p`, `F = newInfectionMatrix p`, `V = transferMatrix p`. Then:

1. `x*` is an equilibrium.
2. The infected components of the field split as `ℱ - 𝒱` (new infections `newInfections`, other
   transfers `transfers`), whose Jacobians in `(E, I, A, Q, H)` at `x*` are `F` and `V`; `F` is
   entrywise nonnegative and `V` is a nonsingular M-matrix.
3. `R_c`, the formula `Rc p`, is the spectral radius of `F V⁻¹` (`NextGenerationMatrix.R0`);
   `F V⁻¹` vanishes outside its first row, and its `(0, 0)` entry is `R_c`.
4. The Jacobian of the field at `x*` is the block lower-triangular matrix
   `jacobian p = [[F - V, 0], [C, D]]`, with `C = crossBlock p` and `D = uninfectedBlock p`; it
   is Hurwitz iff `R_c < 1`, and for `R_c > 1` it has an eigenvalue with positive real part.
5. If `R_c < 1`, `x*` is locally exponentially stable: there are `δ, K, α > 0` such that every
   state `x₀` with `‖x₀ - x*‖ < δ` starts a solution, and every solution `x` with `x 0 = x₀`
   satisfies `‖x t - x*‖ ≤ K e^{-α t} ‖x₀ - x*‖` for every `t ≥ 0`.
6. If `R_c > 1`, `x*` is unstable in the feasible region: for some `ε > 0`, every `δ > 0` has a
   state `x₀` of `feasibleRegion p` with `‖x₀ - x*‖ < δ` from which every solution reaches
   distance at least `ε` from `x*`.
7. If `R_c ≤ 1`, `x*` is globally asymptotically stable in the feasible region: for every
   `ε > 0` some `δ > 0` keeps every solution starting in `feasibleRegion p` within `δ` of `x*`
   within `ε` of it at all times `t ≥ 0`, and every solution starting in `feasibleRegion p`
   tends to `x*`.
8. Every state of `feasibleRegion p` starts a solution, and every solution starting in
   `feasibleRegion p` stays in it.
9. With every control set to zero (`Parameters.withoutControls`), the spectral radius of the
   next-generation matrix is the basic reproduction number
   `R₀ = β σ (ε + μ) (κ₂ κ₄ κ₅ η θ₂ + κ₃ κ₄ αᵢ ρ θ₁ + κ₂ κ₃ ρ θ₃ α_q + κ₃ κ₄ κ₅ θ₁) Λ /
   (κ₁ κ₂ κ₃ κ₄ κ₅ μ (ε + ω + μ))`, with `κ₁ = σ + μ`, `κ₂ = αᵢ + γᵢ + d + μ`, `κ₃ = γₐ + μ`,
   `κ₄ = α_q + γ_q + μ`, `κ₅ = γ_h + d + μ` and `θ₃ = 1 - θ₁ - θ₂` (Eq. (10)); it is the sum
   `R₀ = R_{0I} + R_{0A} + R_{0H}` of the symptomatic, asymptomatic and hospitalized
   contributions `β σ (ε + μ) θ₁ Λ / (κ₁ κ₂ μ (ε + ω + μ))`,
   `β σ (ε + μ) η θ₂ Λ / (κ₁ κ₃ μ (ε + ω + μ))` and
   `β σ (ε + μ) ρ (κ₄ αᵢ θ₁ + κ₂ α_q θ₃) Λ / (κ₁ κ₂ κ₄ κ₅ μ (ε + ω + μ))` (Eq. (11)). -/
theorem control_reproduction_number (p : Parameters) (hp : p.IsAdmissible) :
    field p (dfe p) = 0 ∧
    ((∀ x i, field p x (.inl i) = newInfections p x i - transfers p x i) ∧
      HasFDerivAt (fun y : Fin 5 → ℝ => newInfections p (Sum.elim y ![p.Sstar, p.Sqstar, 0]))
        (LinearMap.toContinuousLinearMap (Matrix.toLin' (newInfectionMatrix p))) 0 ∧
      HasFDerivAt (fun y : Fin 5 → ℝ => transfers p (Sum.elim y ![p.Sstar, p.Sqstar, 0]))
        (LinearMap.toContinuousLinearMap (Matrix.toLin' (transferMatrix p))) 0 ∧
      (∀ i j, 0 ≤ newInfectionMatrix p i j) ∧ (transferMatrix p).IsNonsingularMMatrix) ∧
    (NextGenerationMatrix.R0 (newInfectionMatrix p) (transferMatrix p) = Rc p ∧
      (∀ i j, i ≠ 0 → (newInfectionMatrix p * (transferMatrix p)⁻¹) i j = 0) ∧
      (newInfectionMatrix p * (transferMatrix p)⁻¹) 0 0 = Rc p) ∧
    (HasFDerivAt (field p) (LinearMap.toContinuousLinearMap (Matrix.toLin' (jacobian p)))
        (dfe p) ∧
      ((jacobian p).IsHurwitz ↔ Rc p < 1) ∧
      (1 < Rc p → ∃ μ ∈ spectrum ℂ ((jacobian p).map (algebraMap ℝ ℂ)), 0 < μ.re)) ∧
    (Rc p < 1 → ∃ δ K α : ℝ, 0 < δ ∧ 0 < K ∧ 0 < α ∧ ∀ x₀, ‖x₀ - dfe p‖ < δ →
      (∃ x, IsSolution p x ∧ x 0 = x₀) ∧
      ∀ x, IsSolution p x → x 0 = x₀ → ∀ t, 0 ≤ t →
        ‖x t - dfe p‖ ≤ K * Real.exp (-(α * t)) * ‖x₀ - dfe p‖) ∧
    (1 < Rc p → ∃ ε > 0, ∀ δ > 0, ∃ x₀ ∈ feasibleRegion p, ‖x₀ - dfe p‖ < δ ∧
      ∀ x, IsSolution p x → x 0 = x₀ → ∃ t, 0 ≤ t ∧ ε ≤ ‖x t - dfe p‖) ∧
    (Rc p ≤ 1 →
      (∀ ε > 0, ∃ δ > 0, ∀ x, IsSolution p x → x 0 ∈ feasibleRegion p → ‖x 0 - dfe p‖ < δ →
        ∀ t, 0 ≤ t → ‖x t - dfe p‖ < ε) ∧
      ∀ x, IsSolution p x → x 0 ∈ feasibleRegion p → Tendsto x atTop (𝓝 (dfe p))) ∧
    ((∀ x₀ ∈ feasibleRegion p, ∃ x, IsSolution p x ∧ x 0 = x₀) ∧
      ∀ x, IsSolution p x → x 0 ∈ feasibleRegion p → ∀ t, 0 ≤ t → x t ∈ feasibleRegion p) ∧
    (NextGenerationMatrix.R0 (newInfectionMatrix p.withoutControls)
        (transferMatrix p.withoutControls) =
      p.β * p.σ * (p.ε + p.μ) * ((p.αi + p.γi + p.d + p.μ) * (p.αq + p.γq + p.μ) *
          (p.γh + p.d + p.μ) * p.η * p.θ₂ +
        (p.γa + p.μ) * (p.αq + p.γq + p.μ) * p.αi * p.ρ * p.θ₁ +
        (p.αi + p.γi + p.d + p.μ) * (p.γa + p.μ) * p.ρ * p.θ₃ * p.αq +
        (p.γa + p.μ) * (p.αq + p.γq + p.μ) * (p.γh + p.d + p.μ) * p.θ₁) * p.Λ /
        ((p.σ + p.μ) * (p.αi + p.γi + p.d + p.μ) * (p.γa + p.μ) * (p.αq + p.γq + p.μ) *
          (p.γh + p.d + p.μ) * (p.μ * (p.ε + p.ω + p.μ))) ∧
      NextGenerationMatrix.R0 (newInfectionMatrix p.withoutControls)
          (transferMatrix p.withoutControls) =
        p.β * p.σ * (p.ε + p.μ) * p.θ₁ * p.Λ /
            ((p.σ + p.μ) * (p.αi + p.γi + p.d + p.μ) * (p.μ * (p.ε + p.ω + p.μ))) +
          p.β * p.σ * (p.ε + p.μ) * p.η * p.θ₂ * p.Λ /
            ((p.σ + p.μ) * (p.γa + p.μ) * (p.μ * (p.ε + p.ω + p.μ))) +
          p.β * p.σ * (p.ε + p.μ) * p.ρ *
              ((p.αq + p.γq + p.μ) * p.αi * p.θ₁ + (p.αi + p.γi + p.d + p.μ) * p.αq * p.θ₃) *
              p.Λ /
            ((p.σ + p.μ) * (p.αi + p.γi + p.d + p.μ) * (p.αq + p.γq + p.μ) *
              (p.γh + p.d + p.μ) * (p.μ * (p.ε + p.ω + p.μ)))) := by
  have hμ := hp.μ_pos.ne'
  have hε : p.ε + p.ω + p.μ ≠ 0 := by linarith [hp.ε_nonneg, hp.ω_nonneg, hp.μ_pos]
  have hF := newInfectionMatrix_nonneg hp
  have hV := transferMatrix_isNonsingularMMatrix hp
  have hD := uninfectedBlock_isHurwitz hp.μ_pos hp.ω_nonneg hp.ε_nonneg
  refine ⟨field_dfe hμ hε, ⟨field_inl p, hasFDerivAt_newInfections p,
    hasFDerivAt_transfers p _, hF, hV⟩, ⟨R0_eq_Rc hp, newInfectionMatrix_mul_inv hp⟩,
    ⟨hasFDerivAt_field_dfe p, ?_, ?_⟩, ?_,
    unstable_of_one_lt_Rc hp, fun hRc => ⟨?_, fun x hx h0 => tendsto_dfe hp hRc hx h0⟩,
    ⟨fun x₀ h₀ => ?_, fun x hx h0 t ht =>
      mapsTo_feasibleRegion hp (fun u hu => hx u hu.1) h0 t ⟨ht, le_rfl⟩⟩, ?_⟩
  · rw [jacobian, NextGenerationMatrix.isHurwitz_fromBlocks_zero₁₂_iff, and_iff_left hD,
      NextGenerationMatrix.isHurwitz_sub_iff_R0_lt_one hF hV, R0_eq_Rc hp]
  · intro hRc
    exact NextGenerationMatrix.exists_re_pos_jacobian_of_one_lt_R0 (crossBlock p)
      (uninfectedBlock p) hF hV (by rwa [R0_eq_Rc hp])
  · intro hRc
    have hJ : (jacobian p).IsHurwitz := by
      rw [jacobian, NextGenerationMatrix.isHurwitz_fromBlocks_zero₁₂_iff, and_iff_left hD,
        NextGenerationMatrix.isHurwitz_sub_iff_R0_lt_one hF hV, R0_eq_Rc hp]
      exact hRc
    obtain ⟨δ, K, α, hδ, hK, hα, h⟩ :=
      MathlibExt.Analysis.ODE.LinearizedStability.exists_solution_and_decay_of_contDiffAt
        (field_dfe hμ hε) (hasFDerivAt_field_dfe p) hJ (field_contDiff p).contDiffAt
    refine ⟨δ, K, α, hδ, hK, hα, fun x₀ hx₀ => ⟨?_, (h x₀ hx₀).2⟩⟩
    obtain ⟨x, hx0, hx⟩ := (h x₀ hx₀).1
    exact ⟨x, hx, hx0⟩
  · obtain ⟨C, hC, hCx⟩ := exists_norm_sub_dfe_le hp hRc
    intro ε hε0
    refine ⟨ε / (2 * C), by positivity, fun x hx h0 hδ t ht => ?_⟩
    calc ‖x t - dfe p‖ ≤ C * ‖x 0 - dfe p‖ := hCx x hx h0 t ht
      _ ≤ C * (ε / (2 * C)) := mul_le_mul_of_nonneg_left hδ.le hC.le
      _ = ε / 2 := by field_simp
      _ < ε := half_lt_self hε0
  · obtain ⟨x, hx0, hx, -⟩ := exists_solution hp h₀
    exact ⟨x, hx, hx0⟩
  · rw [R0_eq_Rc hp.withoutControls]
    exact Rc_withoutControls hp

end Domains.Biology.Epidemiology.SEIAQHRInterventions
