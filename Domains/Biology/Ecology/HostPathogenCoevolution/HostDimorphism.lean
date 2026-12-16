/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.HostPathogenCoevolution.AdaptiveDynamics
import MathlibExt.Analysis.Calculus.StrictSecondDerivativeTest
import MathlibExt.Analysis.ODE.LinearizedStabilityExistence
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Continuously stable strategies after the branching of host resistance

After the evolutionary branching of host resistance, host strains with resistances `x₁₁` and
`x₁₂` share one pathogen with virulence `x₂`. With `bᵢ = b(x₁ᵢ)`, `βᵢ = β(x₁ᵢ - x₂)` and
`α = α(x₂)`, the endemic equilibrium of the two-host model is

  `S₁* = d₁ / (m₁ (β₁ - β₂)²)`,   `S₂* = d₂ / (m₁ (β₁ - β₂)²)`,   `I* = (b₁ - b₂) / (β₁ - β₂)`,

`d₁ = m₁ (b₂ + α) (β₁ - β₂) - (b₂ - m₀) β₁ β₂ + (b₁ - m₀) β₂²`,
`d₂ = -m₁ (b₁ + α) (β₁ - β₂) - (b₁ - m₀) β₁ β₂ + (b₂ - m₀) β₁²`
(`Params.twoHostS₁`, `Params.twoHostS₂`, `Params.twoHostI`). A rare mutant host `y₁` or pathogen
`y₂` in this community has invasion fitness

  `h₁(y₁; x) = b(y₁) - β(y₁ - x₂) I* - m(N*)`,
  `h₂(y₂; x) = β(x₁₁ - y₂) S₁* + β(x₁₂ - y₂) S₂* - α(y₂) - m(N*)`

(`Params.twoHostHostFitness`, `Params.twoHostPathogenFitness`), `N* = S₁* + S₂* + I*`, and the
canonical equation for `x = (x₁₁, x₁₂, x₂)` is

  `dx₁₁/dτ = ½ μ₁₁ σ₁₁² S₁* g₁₁`,  `dx₁₂/dτ = ½ μ₁₂ σ₁₂² S₂* g₁₂`,  `dx₂/dτ = ½ μ₂ σ₂² I* g₂`,

`g₁ᵢ = ∂h₁/∂y₁` at `y₁ = x₁ᵢ` and `g₂ = ∂h₂/∂y₂` at `y₂ = x₂`
(`Params.twoHostCanonicalField`, with Jacobian `Params.twoHostCanonicalJacobian`).

## Main results

* `Params.twoHost_continuouslyStable`: at a singular strategy of this canonical equation with
  `β(x₁₁ - x₂) ≠ β(x₁₂ - x₂)`, where `b`, `α` and `β` are twice continuously differentiable,
  if the Jacobian is Hurwitz (convergence stability) and
  `b''(x₁ᵢ) - β''(x₁ᵢ - x₂) I* < 0` for `i = 1, 2` and
  `β''(x₁₁ - x₂) S₁* + β''(x₁₂ - x₂) S₂* - α''(x₂) < 0`, then the canonical equation converges to
  the singular strategy from nearby, exponentially fast, and no nearby mutant host or pathogen
  can invade: the singular strategy is continuously stable.

## References

* Y. Yang, C. Ma and J. Zu, *Coevolutionary dynamics of host-pathogen interaction with
  density-dependent mortality*, J. Math. Biol. 85 (2022), article 15, equations (21)–(26) and
  Theorem 3. <https://doi.org/10.1007/s00285-022-01782-8>
-/

@[expose] public section

open Filter Set Real
open scoped Topology

namespace Domains.Biology.Ecology.HostPathogenCoevolution

namespace Params

variable (P : Params)

/-- **Endemic density of the first host strain in the two-host model.** In the two-host model with
host resistances `x₁₁`, `x₁₂` and pathogen virulence `x₂`, the density `S₁* = d₁ / (m₁ (β₁ - β₂)²)`
with `d₁ = m₁ (b₂ + α) (β₁ - β₂) - (b₂ - m₀) β₁ β₂ + (b₁ - m₀) β₂²`, where `bᵢ = b(x₁ᵢ)`,
`βᵢ = β(x₁ᵢ - x₂)` and `α = α(x₂)`, with a quotient by `0` read as `0`.

Yang, Ma and Zu's version: the same formula, under condition (20).

Source: Yang, Ma and Zu, J. Math. Biol. 85 (2022) 15, as read in the open-access version
(PMC9309463): equation (21). -/
noncomputable def twoHostS₁ (x₁₁ x₁₂ x₂ : ℝ) : ℝ :=
  (P.m₁ * (P.b x₁₂ + P.α x₂) * (P.β (x₁₁ - x₂) - P.β (x₁₂ - x₂)) -
      (P.b x₁₂ - P.m₀) * P.β (x₁₁ - x₂) * P.β (x₁₂ - x₂) +
      (P.b x₁₁ - P.m₀) * P.β (x₁₂ - x₂) ^ 2) /
    (P.m₁ * (P.β (x₁₁ - x₂) - P.β (x₁₂ - x₂)) ^ 2)

/-- **Endemic density of the second host strain in the two-host model.** In the two-host model with
host resistances `x₁₁`, `x₁₂` and pathogen virulence `x₂`, the density `S₂* = d₂ / (m₁ (β₁ - β₂)²)`
with `d₂ = -m₁ (b₁ + α) (β₁ - β₂) - (b₁ - m₀) β₁ β₂ + (b₂ - m₀) β₁²`, where `bᵢ = b(x₁ᵢ)`,
`βᵢ = β(x₁ᵢ - x₂)` and `α = α(x₂)`, with a quotient by `0` read as `0`.

Yang, Ma and Zu's version: the same formula, under condition (20).

Source: Yang, Ma and Zu, J. Math. Biol. 85 (2022) 15, as read in the open-access version
(PMC9309463): equation (21). -/
noncomputable def twoHostS₂ (x₁₁ x₁₂ x₂ : ℝ) : ℝ :=
  (-(P.m₁ * (P.b x₁₁ + P.α x₂) * (P.β (x₁₁ - x₂) - P.β (x₁₂ - x₂))) -
      (P.b x₁₁ - P.m₀) * P.β (x₁₁ - x₂) * P.β (x₁₂ - x₂) +
      (P.b x₁₂ - P.m₀) * P.β (x₁₁ - x₂) ^ 2) /
    (P.m₁ * (P.β (x₁₁ - x₂) - P.β (x₁₂ - x₂)) ^ 2)

/-- **Endemic infected density of the two-host model.** In the two-host model with host resistances
`x₁₁`, `x₁₂` and pathogen virulence `x₂`, the density
`I* = (b(x₁₁) - b(x₁₂)) / (β(x₁₁ - x₂) - β(x₁₂ - x₂))`, with a quotient by `0` read as `0`.

Yang, Ma and Zu's version: the same formula, under condition (20).

Source: Yang, Ma and Zu, J. Math. Biol. 85 (2022) 15, as read in the open-access version
(PMC9309463): equation (21). -/
noncomputable def twoHostI (x₁₁ x₁₂ x₂ : ℝ) : ℝ :=
  (P.b x₁₁ - P.b x₁₂) / (P.β (x₁₁ - x₂) - P.β (x₁₂ - x₂))

/-- **Invasion fitness of a mutant host in the two-host community.** The per-capita growth rate
`h₁(y₁; x₁₁, x₁₂, x₂) = b(y₁) - β(y₁ - x₂) I* - m(S₁* + S₂* + I*)` of a rare mutant host with
resistance `y₁` in the resident two-host community at `(S₁*, S₂*, I*)`, with `m(N) = m₀ + m₁ N`.

Yang, Ma and Zu's version: the same formula, under condition (20), for positive rates.

Source: Yang, Ma and Zu, J. Math. Biol. 85 (2022) 15, as read in the open-access version
(PMC9309463): equation (22). -/
noncomputable def twoHostHostFitness (y₁ x₁₁ x₁₂ x₂ : ℝ) : ℝ :=
  P.b y₁ - P.β (y₁ - x₂) * P.twoHostI x₁₁ x₁₂ x₂ -
    P.mortality (P.twoHostS₁ x₁₁ x₁₂ x₂ + P.twoHostS₂ x₁₁ x₁₂ x₂ + P.twoHostI x₁₁ x₁₂ x₂)

/-- **Invasion fitness of a mutant pathogen in the two-host community.** The per-capita growth rate
`h₂(y₂; x₁₁, x₁₂, x₂) = β(x₁₁ - y₂) S₁* + β(x₁₂ - y₂) S₂* - α(y₂) - m(S₁* + S₂* + I*)` of a rare
mutant pathogen with virulence `y₂` in the resident two-host community at `(S₁*, S₂*, I*)`, with
`m(N) = m₀ + m₁ N`.

Yang, Ma and Zu's version: the same formula, under condition (20), for positive rates.

Source: Yang, Ma and Zu, J. Math. Biol. 85 (2022) 15, as read in the open-access version
(PMC9309463): equation (23). -/
noncomputable def twoHostPathogenFitness (y₂ x₁₁ x₁₂ x₂ : ℝ) : ℝ :=
  P.β (x₁₁ - y₂) * P.twoHostS₁ x₁₁ x₁₂ x₂ + P.β (x₁₂ - y₂) * P.twoHostS₂ x₁₁ x₁₂ x₂ - P.α y₂ -
    P.mortality (P.twoHostS₁ x₁₁ x₁₂ x₂ + P.twoHostS₂ x₁₁ x₁₂ x₂ + P.twoHostI x₁₁ x₁₂ x₂)

/-- **Canonical equation of the two-host community.** The vector field
`(½ μ₀ σ₀² S₁* g₁₁, ½ μ₁ σ₁² S₂* g₁₂, ½ μ₂ σ₂² I* g₂)` at the traits `x = (x₁₁, x₁₂, x₂)`, for real
parameters `μ = (μ₀, μ₁, μ₂)` and `σ = (σ₀, σ₁, σ₂)`, with the selection gradients `g₁ᵢ = ∂h₁/∂y₁`
at `y₁ = x₁ᵢ` and `g₂ = ∂h₂/∂y₂` at `y₂ = x₂` (a derivative that does not exist is read as `0`).

Yang, Ma and Zu's version: `μ₀, μ₁, μ₂` are the probabilities `μ₁₁, μ₁₂, μ₂` that a birth is a
mutant and `σ₀², σ₁², σ₂²` the variances `σ₁₁², σ₁₂², σ₂²` of the mutational effects, for the
two host strains and the pathogen, and the selection gradients are, for differentiable rates,
`g₁ᵢ = b'(x₁ᵢ) - β'(x₁ᵢ - x₂) I*` and `g₂ = -β'(x₁₁ - x₂) S₁* - β'(x₁₂ - x₂) S₂* - α'(x₂)`
(equation (24)).

Source: Yang, Ma and Zu, J. Math. Biol. 85 (2022) 15, as read in the open-access version
(PMC9309463): equations (24)–(25). -/
noncomputable def twoHostCanonicalField (μ σ : Fin 3 → ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![1 / 2 * μ 0 * σ 0 ^ 2 * P.twoHostS₁ (x 0) (x 1) (x 2) *
      deriv (fun y => P.twoHostHostFitness y (x 0) (x 1) (x 2)) (x 0),
    1 / 2 * μ 1 * σ 1 ^ 2 * P.twoHostS₂ (x 0) (x 1) (x 2) *
      deriv (fun y => P.twoHostHostFitness y (x 0) (x 1) (x 2)) (x 1),
    1 / 2 * μ 2 * σ 2 ^ 2 * P.twoHostI (x 0) (x 1) (x 2) *
      deriv (fun y => P.twoHostPathogenFitness y (x 0) (x 1) (x 2)) (x 2)]

/-- **Jacobian of the canonical equation of the two-host community.** The matrix of the Fréchet
derivative of `Params.twoHostCanonicalField` at the traits `x` (the zero matrix where the field is
not differentiable).

Source: derived here. Yang, Ma and Zu, J. Math. Biol. 85 (2022) 15, as read in the open-access
version (PMC9309463), §3.4, write no Jacobian of the canonical equation (25) and study its
convergence stability by numerical simulation. -/
noncomputable def twoHostCanonicalJacobian (μ σ : Fin 3 → ℝ) (x : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  LinearMap.toMatrix' (fderiv ℝ (P.twoHostCanonicalField μ σ) x).toLinearMap

/-! ### Equilibrium identities and derivatives -/

section Identities

variable {P} {x₁₁ x₁₂ x₂ : ℝ}

-- The resident strains are neutral against themselves at the equilibrium (21).
theorem twoHostHostFitness_self₁ (hβ : P.β (x₁₁ - x₂) ≠ P.β (x₁₂ - x₂)) :
    P.twoHostHostFitness x₁₁ x₁₁ x₁₂ x₂ = 0 := by
  have h := sub_ne_zero.2 hβ
  have hm := P.m₁_pos.ne'
  simp only [twoHostHostFitness, twoHostS₁, twoHostS₂, twoHostI, mortality]
  field_simp
  ring

theorem twoHostHostFitness_self₂ (hβ : P.β (x₁₁ - x₂) ≠ P.β (x₁₂ - x₂)) :
    P.twoHostHostFitness x₁₂ x₁₁ x₁₂ x₂ = 0 := by
  have h := sub_ne_zero.2 hβ
  have hm := P.m₁_pos.ne'
  simp only [twoHostHostFitness, twoHostS₁, twoHostS₂, twoHostI, mortality]
  field_simp
  ring

theorem twoHostPathogenFitness_self (hβ : P.β (x₁₁ - x₂) ≠ P.β (x₁₂ - x₂)) :
    P.twoHostPathogenFitness x₂ x₁₁ x₁₂ x₂ = 0 := by
  have h := sub_ne_zero.2 hβ
  have hm := P.m₁_pos.ne'
  simp only [twoHostPathogenFitness, twoHostS₁, twoHostS₂, twoHostI, mortality]
  field_simp
  ring

theorem hasDerivAt_twoHostHostFitness {y : ℝ} (hb : DifferentiableAt ℝ P.b y)
    (hβ : DifferentiableAt ℝ P.β (y - x₂)) :
    HasDerivAt (fun y => P.twoHostHostFitness y x₁₁ x₁₂ x₂)
      (deriv P.b y - deriv P.β (y - x₂) * P.twoHostI x₁₁ x₁₂ x₂) y :=
  (hb.hasDerivAt.sub ((hβ.hasDerivAt.comp_sub_const y x₂).mul_const _)).sub_const _

theorem hasDerivAt_twoHostPathogenFitness {y : ℝ} (hα : DifferentiableAt ℝ P.α y)
    (hβ₁ : DifferentiableAt ℝ P.β (x₁₁ - y)) (hβ₂ : DifferentiableAt ℝ P.β (x₁₂ - y)) :
    HasDerivAt (fun y => P.twoHostPathogenFitness y x₁₁ x₁₂ x₂)
      (-(deriv P.β (x₁₁ - y) * P.twoHostS₁ x₁₁ x₁₂ x₂) -
        deriv P.β (x₁₂ - y) * P.twoHostS₂ x₁₁ x₁₂ x₂ - deriv P.α y) y := by
  have := ((((hβ₁.hasDerivAt.comp_const_sub x₁₁ y).mul_const (P.twoHostS₁ x₁₁ x₁₂ x₂)).add
    ((hβ₂.hasDerivAt.comp_const_sub x₁₂ y).mul_const (P.twoHostS₂ x₁₁ x₁₂ x₂))).sub
    hα.hasDerivAt).sub_const
    (P.mortality (P.twoHostS₁ x₁₁ x₁₂ x₂ + P.twoHostS₂ x₁₁ x₁₂ x₂ + P.twoHostI x₁₁ x₁₂ x₂))
  exact this.congr_deriv (by ring)

-- Second derivatives in the mutant traits.
theorem deriv_deriv_twoHostHostFitness {x : ℝ} (hb : ContDiffAt ℝ 2 P.b x)
    (hβ : ContDiffAt ℝ 2 P.β (x - x₂)) :
    deriv (deriv fun y => P.twoHostHostFitness y x₁₁ x₁₂ x₂) x =
      deriv (deriv P.b) x - deriv (deriv P.β) (x - x₂) * P.twoHostI x₁₁ x₁₂ x₂ := by
  have hb' := hb.eventually (by simp)
  have hβ' : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 P.β (y - x₂) :=
    ((continuous_sub_right x₂).tendsto x).eventually (hβ.eventually (by simp))
  have heq : (deriv fun y => P.twoHostHostFitness y x₁₁ x₁₂ x₂) =ᶠ[𝓝 x]
      fun y => deriv P.b y - deriv P.β (y - x₂) * P.twoHostI x₁₁ x₁₂ x₂ := by
    filter_upwards [hb', hβ'] with y h1 h2
    exact (hasDerivAt_twoHostHostFitness (h1.differentiableAt (by simp))
      (h2.differentiableAt (by simp))).deriv
  rw [heq.deriv_eq]
  have d1 : DifferentiableAt ℝ (deriv P.b) x :=
    (hb.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)
  have d2 : DifferentiableAt ℝ (deriv P.β) (x - x₂) :=
    (hβ.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)
  exact (d1.hasDerivAt.sub ((d2.hasDerivAt.comp_sub_const x x₂).mul_const _)).deriv

theorem deriv_deriv_twoHostPathogenFitness (hα : ContDiffAt ℝ 2 P.α x₂)
    (hβ₁ : ContDiffAt ℝ 2 P.β (x₁₁ - x₂)) (hβ₂ : ContDiffAt ℝ 2 P.β (x₁₂ - x₂)) :
    deriv (deriv fun y => P.twoHostPathogenFitness y x₁₁ x₁₂ x₂) x₂ =
      deriv (deriv P.β) (x₁₁ - x₂) * P.twoHostS₁ x₁₁ x₁₂ x₂ +
        deriv (deriv P.β) (x₁₂ - x₂) * P.twoHostS₂ x₁₁ x₁₂ x₂ - deriv (deriv P.α) x₂ := by
  have hα' := hα.eventually (by simp)
  have hβ₁' : ∀ᶠ y in 𝓝 x₂, ContDiffAt ℝ 2 P.β (x₁₁ - y) :=
    ((continuous_sub_left x₁₁).tendsto x₂).eventually (hβ₁.eventually (by simp))
  have hβ₂' : ∀ᶠ y in 𝓝 x₂, ContDiffAt ℝ 2 P.β (x₁₂ - y) :=
    ((continuous_sub_left x₁₂).tendsto x₂).eventually (hβ₂.eventually (by simp))
  have heq : (deriv fun y => P.twoHostPathogenFitness y x₁₁ x₁₂ x₂) =ᶠ[𝓝 x₂]
      fun y => -(deriv P.β (x₁₁ - y) * P.twoHostS₁ x₁₁ x₁₂ x₂) -
        deriv P.β (x₁₂ - y) * P.twoHostS₂ x₁₁ x₁₂ x₂ - deriv P.α y := by
    filter_upwards [hα', hβ₁', hβ₂'] with y h1 h2 h3
    exact (hasDerivAt_twoHostPathogenFitness (h1.differentiableAt (by simp))
      (h2.differentiableAt (by simp)) (h3.differentiableAt (by simp))).deriv
  rw [heq.deriv_eq]
  have d1 : DifferentiableAt ℝ (deriv P.α) x₂ :=
    (hα.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)
  have d2 : DifferentiableAt ℝ (deriv P.β) (x₁₁ - x₂) :=
    (hβ₁.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)
  have d3 : DifferentiableAt ℝ (deriv P.β) (x₁₂ - x₂) :=
    (hβ₂.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)
  have := ((((d2.hasDerivAt.comp_const_sub x₁₁ x₂).mul_const (P.twoHostS₁ x₁₁ x₁₂ x₂)).neg.sub
    ((d3.hasDerivAt.comp_const_sub x₁₂ x₂).mul_const (P.twoHostS₂ x₁₁ x₁₂ x₂))).sub
    d1.hasDerivAt)
  exact this.deriv.trans (by ring)

end Identities

/-! ### The canonical equation near a singular strategy -/

section Canonical

variable {P} {x₁₁ x₁₂ x₂ : ℝ} {μ σ : Fin 3 → ℝ}

-- The equilibrium densities (21) are `C¹` in the traits where `β(x₁₁ - x₂) ≠ β(x₁₂ - x₂)`.
private theorem contDiffAt_twoHost (hb₁ : ContDiffAt ℝ 1 P.b x₁₁)
    (hb₂ : ContDiffAt ℝ 1 P.b x₁₂) (hα : ContDiffAt ℝ 1 P.α x₂)
    (hβ₁ : ContDiffAt ℝ 1 P.β (x₁₁ - x₂)) (hβ₂ : ContDiffAt ℝ 1 P.β (x₁₂ - x₂))
    (hβ : P.β (x₁₁ - x₂) ≠ P.β (x₁₂ - x₂)) :
    ContDiffAt ℝ 1 (fun x : Fin 3 → ℝ => P.twoHostS₁ (x 0) (x 1) (x 2)) ![x₁₁, x₁₂, x₂] ∧
    ContDiffAt ℝ 1 (fun x : Fin 3 → ℝ => P.twoHostS₂ (x 0) (x 1) (x 2)) ![x₁₁, x₁₂, x₂] ∧
    ContDiffAt ℝ 1 (fun x : Fin 3 → ℝ => P.twoHostI (x 0) (x 1) (x 2)) ![x₁₁, x₁₂, x₂] := by
  have p0 : ContDiffAt ℝ 1 (fun x : Fin 3 → ℝ => x 0) ![x₁₁, x₁₂, x₂] :=
    contDiffAt_apply ℝ (fun _ : Fin 3 => ℝ) 0 _
  have p1 : ContDiffAt ℝ 1 (fun x : Fin 3 → ℝ => x 1) ![x₁₁, x₁₂, x₂] :=
    contDiffAt_apply ℝ (fun _ : Fin 3 => ℝ) 1 _
  have p2 : ContDiffAt ℝ 1 (fun x : Fin 3 → ℝ => x 2) ![x₁₁, x₁₂, x₂] :=
    contDiffAt_apply ℝ (fun _ : Fin 3 => ℝ) 2 _
  have b₁' : ContDiffAt ℝ 1 (fun x : Fin 3 → ℝ => P.b (x 0)) ![x₁₁, x₁₂, x₂] := by
    have := hb₁.comp ![x₁₁, x₁₂, x₂] p0
    exact this
  have b₂' : ContDiffAt ℝ 1 (fun x : Fin 3 → ℝ => P.b (x 1)) ![x₁₁, x₁₂, x₂] := by
    have := hb₂.comp ![x₁₁, x₁₂, x₂] p1
    exact this
  have a' : ContDiffAt ℝ 1 (fun x : Fin 3 → ℝ => P.α (x 2)) ![x₁₁, x₁₂, x₂] := by
    have := hα.comp ![x₁₁, x₁₂, x₂] p2
    exact this
  have c₁' : ContDiffAt ℝ 1 (fun x : Fin 3 → ℝ => P.β (x 0 - x 2)) ![x₁₁, x₁₂, x₂] := by
    have := hβ₁.comp ![x₁₁, x₁₂, x₂] (p0.sub p2)
    exact this
  have c₂' : ContDiffAt ℝ 1 (fun x : Fin 3 → ℝ => P.β (x 1 - x 2)) ![x₁₁, x₁₂, x₂] := by
    have := hβ₂.comp ![x₁₁, x₁₂, x₂] (p1.sub p2)
    exact this
  have hd : P.β (x₁₁ - x₂) - P.β (x₁₂ - x₂) ≠ 0 := sub_ne_zero.2 hβ
  have hden : P.m₁ * (P.β (x₁₁ - x₂) - P.β (x₁₂ - x₂)) ^ 2 ≠ 0 :=
    mul_ne_zero P.m₁_pos.ne' (pow_ne_zero 2 hd)
  refine ⟨?_, ?_, ?_⟩
  · exact ((((contDiffAt_const.mul (b₂'.add a')).mul (c₁'.sub c₂')).sub
      (((b₂'.sub contDiffAt_const).mul c₁').mul c₂')).add
      ((b₁'.sub contDiffAt_const).mul (c₂'.pow 2))).div
      (contDiffAt_const.mul ((c₁'.sub c₂').pow 2)) hden
  · exact ((((contDiffAt_const.mul (b₁'.add a')).mul (c₁'.sub c₂')).neg.sub
      (((b₁'.sub contDiffAt_const).mul c₁').mul c₂')).add
      ((b₂'.sub contDiffAt_const).mul (c₁'.pow 2))).div
      (contDiffAt_const.mul ((c₁'.sub c₂').pow 2)) hden
  · exact (b₁'.sub b₂').div (c₁'.sub c₂') hd

-- The canonical equation (25) is `C¹` near a trait vector with `β(x₁₁ - x₂) ≠ β(x₁₂ - x₂)`.
theorem contDiffAt_twoHostCanonicalField (hb₁ : ContDiffAt ℝ 2 P.b x₁₁)
    (hb₂ : ContDiffAt ℝ 2 P.b x₁₂) (hα : ContDiffAt ℝ 2 P.α x₂)
    (hβ₁ : ContDiffAt ℝ 2 P.β (x₁₁ - x₂)) (hβ₂ : ContDiffAt ℝ 2 P.β (x₁₂ - x₂))
    (hβ : P.β (x₁₁ - x₂) ≠ P.β (x₁₂ - x₂)) :
    ContDiffAt ℝ 1 (P.twoHostCanonicalField μ σ) ![x₁₁, x₁₂, x₂] := by
  obtain ⟨hS₁, hS₂, hI⟩ := contDiffAt_twoHost (hb₁.of_le (by norm_num)) (hb₂.of_le (by norm_num))
    (hα.of_le (by norm_num)) (hβ₁.of_le (by norm_num)) (hβ₂.of_le (by norm_num)) hβ
  have p0 : ContDiffAt ℝ 1 (fun x : Fin 3 → ℝ => x 0) ![x₁₁, x₁₂, x₂] :=
    contDiffAt_apply ℝ (fun _ : Fin 3 => ℝ) 0 _
  have p1 : ContDiffAt ℝ 1 (fun x : Fin 3 → ℝ => x 1) ![x₁₁, x₁₂, x₂] :=
    contDiffAt_apply ℝ (fun _ : Fin 3 => ℝ) 1 _
  have p2 : ContDiffAt ℝ 1 (fun x : Fin 3 → ℝ => x 2) ![x₁₁, x₁₂, x₂] :=
    contDiffAt_apply ℝ (fun _ : Fin 3 => ℝ) 2 _
  have db₁ : ContDiffAt ℝ 1 (fun x : Fin 3 → ℝ => deriv P.b (x 0)) ![x₁₁, x₁₂, x₂] := by
    have := (hb₁.derivWithin (m := 1) (by norm_num)).comp ![x₁₁, x₁₂, x₂] p0
    exact this
  have db₂ : ContDiffAt ℝ 1 (fun x : Fin 3 → ℝ => deriv P.b (x 1)) ![x₁₁, x₁₂, x₂] := by
    have := (hb₂.derivWithin (m := 1) (by norm_num)).comp ![x₁₁, x₁₂, x₂] p1
    exact this
  have dα : ContDiffAt ℝ 1 (fun x : Fin 3 → ℝ => deriv P.α (x 2)) ![x₁₁, x₁₂, x₂] := by
    have := (hα.derivWithin (m := 1) (by norm_num)).comp ![x₁₁, x₁₂, x₂] p2
    exact this
  have dβ₁ : ContDiffAt ℝ 1 (fun x : Fin 3 → ℝ => deriv P.β (x 0 - x 2)) ![x₁₁, x₁₂, x₂] := by
    have := (hβ₁.derivWithin (m := 1) (by norm_num)).comp ![x₁₁, x₁₂, x₂] (p0.sub p2)
    exact this
  have dβ₂ : ContDiffAt ℝ 1 (fun x : Fin 3 → ℝ => deriv P.β (x 1 - x 2)) ![x₁₁, x₁₂, x₂] := by
    have := (hβ₂.derivWithin (m := 1) (by norm_num)).comp ![x₁₁, x₁₂, x₂] (p1.sub p2)
    exact this
  -- if `f` is `C²` at `g x` and `g` is continuous, `f` is differentiable at `g y` for `y` near `x`
  have hdiff : ∀ {f : ℝ → ℝ} {g : (Fin 3 → ℝ) → ℝ}, Continuous g →
      ContDiffAt ℝ 2 f (g ![x₁₁, x₁₂, x₂]) →
      ∀ᶠ y in 𝓝 ![x₁₁, x₁₂, x₂], DifferentiableAt ℝ f (g y) := fun hg hf =>
    (hg.tendsto _).eventually ((hf.eventually (by simp)).mono fun _ h => h.differentiableAt
      (by simp))
  -- near the trait vector, the selection gradients are given by the derivative formulas
  have e₁ : ∀ᶠ x : Fin 3 → ℝ in 𝓝 ![x₁₁, x₁₂, x₂],
      deriv (fun y => P.twoHostHostFitness y (x 0) (x 1) (x 2)) (x 0) =
        deriv P.b (x 0) - deriv P.β (x 0 - x 2) * P.twoHostI (x 0) (x 1) (x 2) := by
    filter_upwards [hdiff (g := fun x : Fin 3 → ℝ => x 0)
        (continuous_apply 0) hb₁,
      hdiff (g := fun x : Fin 3 → ℝ => x 0 - x 2)
        ((continuous_apply 0).sub (continuous_apply 2)) hβ₁] with x h1 h2
    exact (hasDerivAt_twoHostHostFitness h1 h2).deriv
  have e₂ : ∀ᶠ x : Fin 3 → ℝ in 𝓝 ![x₁₁, x₁₂, x₂],
      deriv (fun y => P.twoHostHostFitness y (x 0) (x 1) (x 2)) (x 1) =
        deriv P.b (x 1) - deriv P.β (x 1 - x 2) * P.twoHostI (x 0) (x 1) (x 2) := by
    filter_upwards [hdiff (g := fun x : Fin 3 → ℝ => x 1)
        (continuous_apply 1) hb₂,
      hdiff (g := fun x : Fin 3 → ℝ => x 1 - x 2)
        ((continuous_apply 1).sub (continuous_apply 2)) hβ₂] with x h1 h2
    exact (hasDerivAt_twoHostHostFitness h1 h2).deriv
  have e₃ : ∀ᶠ x : Fin 3 → ℝ in 𝓝 ![x₁₁, x₁₂, x₂],
      deriv (fun y => P.twoHostPathogenFitness y (x 0) (x 1) (x 2)) (x 2) =
        -(deriv P.β (x 0 - x 2) * P.twoHostS₁ (x 0) (x 1) (x 2)) -
          deriv P.β (x 1 - x 2) * P.twoHostS₂ (x 0) (x 1) (x 2) - deriv P.α (x 2) := by
    filter_upwards [hdiff (g := fun x : Fin 3 → ℝ => x 2)
        (continuous_apply 2) hα,
      hdiff (g := fun x : Fin 3 → ℝ => x 0 - x 2)
        ((continuous_apply 0).sub (continuous_apply 2)) hβ₁,
      hdiff (g := fun x : Fin 3 → ℝ => x 1 - x 2)
        ((continuous_apply 1).sub (continuous_apply 2)) hβ₂] with x h1 h2 h3
    exact (hasDerivAt_twoHostPathogenFitness h1 h2 h3).deriv
  have g₁ : ContDiffAt ℝ 1 (fun x : Fin 3 → ℝ =>
      deriv (fun y => P.twoHostHostFitness y (x 0) (x 1) (x 2)) (x 0)) ![x₁₁, x₁₂, x₂] :=
    (db₁.sub (dβ₁.mul hI)).congr_of_eventuallyEq e₁
  have g₂ : ContDiffAt ℝ 1 (fun x : Fin 3 → ℝ =>
      deriv (fun y => P.twoHostHostFitness y (x 0) (x 1) (x 2)) (x 1)) ![x₁₁, x₁₂, x₂] :=
    (db₂.sub (dβ₂.mul hI)).congr_of_eventuallyEq e₂
  have g₃ : ContDiffAt ℝ 1 (fun x : Fin 3 → ℝ =>
      deriv (fun y => P.twoHostPathogenFitness y (x 0) (x 1) (x 2)) (x 2)) ![x₁₁, x₁₂, x₂] :=
    (((dβ₁.mul hS₁).neg.sub (dβ₂.mul hS₂)).sub dα).congr_of_eventuallyEq e₃
  refine contDiffAt_pi.2 fun i => ?_
  fin_cases i
  · exact (contDiffAt_const.mul hS₁).mul g₁
  · exact (contDiffAt_const.mul hS₂).mul g₂
  · exact (contDiffAt_const.mul hI).mul g₃

theorem twoHostCanonicalField_eq_zero
    (hg₁₁ : deriv (fun y => P.twoHostHostFitness y x₁₁ x₁₂ x₂) x₁₁ = 0)
    (hg₁₂ : deriv (fun y => P.twoHostHostFitness y x₁₁ x₁₂ x₂) x₁₂ = 0)
    (hg₂ : deriv (fun y => P.twoHostPathogenFitness y x₁₁ x₁₂ x₂) x₂ = 0) :
    P.twoHostCanonicalField μ σ ![x₁₁, x₁₂, x₂] = 0 := by
  ext i
  fin_cases i <;> simp [twoHostCanonicalField, hg₁₁, hg₁₂, hg₂]

theorem hasFDerivAt_twoHostCanonicalField {x : Fin 3 → ℝ}
    (hC : ContDiffAt ℝ 1 (P.twoHostCanonicalField μ σ) x) :
    HasFDerivAt (P.twoHostCanonicalField μ σ)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (P.twoHostCanonicalJacobian μ σ x))) x := by
  have h := (hC.differentiableAt (by norm_num)).hasFDerivAt
  convert h using 1
  ext v
  simp [twoHostCanonicalJacobian, Matrix.toLin'_toMatrix']

end Canonical

/-! ### Continuously stable strategies of the two-host community -/

section ContinuouslyStable

variable {P} {x₁₁ x₁₂ x₂ : ℝ} {μ σ : Fin 3 → ℝ}

/-- **Continuously stable strategy of the two-host community.** Let `m₀, m₁ > 0`, let `b` be twice
continuously differentiable near `x₁₁` and `x₁₂`, `α` near `x₂` and `β` near `x₁₁ - x₂` and
`x₁₂ - x₂`, with `β(x₁₁ - x₂) ≠ β(x₁₂ - x₂)`, and let `(x₁₁, x₁₂, x₂)` be a singular strategy of the
canonical equation of the two-host community, `g₁₁ = g₁₂ = g₂ = 0`. If it is convergence stable, the
Jacobian `J` of the canonical equation there being Hurwitz, and `b''(x₁ᵢ) - β''(x₁ᵢ - x₂) I* < 0`
for `i = 1, 2` and `β''(x₁₁ - x₂) S₁* + β''(x₁₂ - x₂) S₂* - α''(x₂) < 0`, then it is continuously
stable:

* there are `δ, C, κ > 0` such that from every initial trait vector within `δ` of
  `(x₁₁, x₁₂, x₂)` the canonical equation has a solution on `[0, ∞)`, and every such solution
  satisfies `‖x(t) - (x₁₁, x₁₂, x₂)‖ ≤ C e^{-κ t} ‖x(0) - (x₁₁, x₁₂, x₂)‖` (sup norm);
* there is `δ > 0` such that every mutant host with `0 < |y₁ - x₁ᵢ| < δ` for `i = 1` or `2` has
  `h₁(y₁; x₁₁, x₁₂, x₂) < 0`, and every mutant pathogen with `0 < |y₂ - x₂| < δ` has
  `h₂(y₂; x₁₁, x₁₂, x₂) < 0` (the singular strategy is evolutionarily stable).

Yang, Ma and Zu's version (Theorem 3): under condition (20), a convergence-stable singular
strategy satisfying condition (26) is a continuously stable strategy, for positive rates.

Source: Yang, Ma and Zu, J. Math. Biol. 85 (2022) 15, as read in the open-access version
(PMC9309463): Theorem 3 and condition (26). -/
theorem twoHost_continuouslyStable (hb₁ : ContDiffAt ℝ 2 P.b x₁₁)
    (hb₂ : ContDiffAt ℝ 2 P.b x₁₂) (hα : ContDiffAt ℝ 2 P.α x₂)
    (hβ₁ : ContDiffAt ℝ 2 P.β (x₁₁ - x₂)) (hβ₂ : ContDiffAt ℝ 2 P.β (x₁₂ - x₂))
    (hβ : P.β (x₁₁ - x₂) ≠ P.β (x₁₂ - x₂))
    (hg₁₁ : deriv (fun y => P.twoHostHostFitness y x₁₁ x₁₂ x₂) x₁₁ = 0)
    (hg₁₂ : deriv (fun y => P.twoHostHostFitness y x₁₁ x₁₂ x₂) x₁₂ = 0)
    (hg₂ : deriv (fun y => P.twoHostPathogenFitness y x₁₁ x₁₂ x₂) x₂ = 0)
    (hJ : (P.twoHostCanonicalJacobian μ σ ![x₁₁, x₁₂, x₂]).IsHurwitz)
    (h₁ : deriv (deriv P.b) x₁₁ - deriv (deriv P.β) (x₁₁ - x₂) * P.twoHostI x₁₁ x₁₂ x₂ < 0)
    (h₂ : deriv (deriv P.b) x₁₂ - deriv (deriv P.β) (x₁₂ - x₂) * P.twoHostI x₁₁ x₁₂ x₂ < 0)
    (h₃ : deriv (deriv P.β) (x₁₁ - x₂) * P.twoHostS₁ x₁₁ x₁₂ x₂ +
      deriv (deriv P.β) (x₁₂ - x₂) * P.twoHostS₂ x₁₁ x₁₂ x₂ - deriv (deriv P.α) x₂ < 0) :
    (∃ δ C κ : ℝ, 0 < δ ∧ 0 < C ∧ 0 < κ ∧ ∀ x₀ : Fin 3 → ℝ, ‖x₀ - ![x₁₁, x₁₂, x₂]‖ < δ →
      (∃ x : ℝ → Fin 3 → ℝ, x 0 = x₀ ∧
        ∀ t, 0 ≤ t → HasDerivAt x (P.twoHostCanonicalField μ σ (x t)) t) ∧
      ∀ x : ℝ → Fin 3 → ℝ, (∀ t, 0 ≤ t → HasDerivAt x (P.twoHostCanonicalField μ σ (x t)) t) →
        x 0 = x₀ → ∀ t, 0 ≤ t →
          ‖x t - ![x₁₁, x₁₂, x₂]‖ ≤ C * exp (-(κ * t)) * ‖x₀ - ![x₁₁, x₁₂, x₂]‖) ∧
    ∃ δ > 0, (∀ y, 0 < |y - x₁₁| → |y - x₁₁| < δ → P.twoHostHostFitness y x₁₁ x₁₂ x₂ < 0) ∧
      (∀ y, 0 < |y - x₁₂| → |y - x₁₂| < δ → P.twoHostHostFitness y x₁₁ x₁₂ x₂ < 0) ∧
      ∀ y, 0 < |y - x₂| → |y - x₂| < δ → P.twoHostPathogenFitness y x₁₁ x₁₂ x₂ < 0 := by
  have hC := contDiffAt_twoHostCanonicalField (μ := μ) (σ := σ) hb₁ hb₂ hα hβ₁ hβ₂ hβ
  refine ⟨MathlibExt.Analysis.ODE.LinearizedStability.exists_solution_and_decay_of_contDiffAt
    (twoHostCanonicalField_eq_zero hg₁₁ hg₁₂ hg₂) (hasFDerivAt_twoHostCanonicalField hC) hJ hC,
    ?_⟩
  have c₁ : ContinuousAt (fun y => P.twoHostHostFitness y x₁₁ x₁₂ x₂) x₁₁ :=
    (hasDerivAt_twoHostHostFitness (hb₁.differentiableAt (by simp))
      (hβ₁.differentiableAt (by simp))).continuousAt
  have c₂ : ContinuousAt (fun y => P.twoHostHostFitness y x₁₁ x₁₂ x₂) x₁₂ :=
    (hasDerivAt_twoHostHostFitness (hb₂.differentiableAt (by simp))
      (hβ₂.differentiableAt (by simp))).continuousAt
  have c₃ : ContinuousAt (fun y => P.twoHostPathogenFitness y x₁₁ x₁₂ x₂) x₂ :=
    (hasDerivAt_twoHostPathogenFitness (hα.differentiableAt (by simp))
      (by simpa using hβ₁.differentiableAt (by simp))
      (by simpa using hβ₂.differentiableAt (by simp))).continuousAt
  obtain ⟨δ₁, hδ₁, k₁⟩ := exists_radius_neg_of_deriv_deriv_neg
    (f := fun y => P.twoHostHostFitness y x₁₁ x₁₂ x₂) (twoHostHostFitness_self₁ hβ) hg₁₁
    (by rw [deriv_deriv_twoHostHostFitness hb₁ hβ₁]; exact h₁) c₁
  obtain ⟨δ₂, hδ₂, k₂⟩ := exists_radius_neg_of_deriv_deriv_neg
    (f := fun y => P.twoHostHostFitness y x₁₁ x₁₂ x₂) (twoHostHostFitness_self₂ hβ) hg₁₂
    (by rw [deriv_deriv_twoHostHostFitness hb₂ hβ₂]; exact h₂) c₂
  obtain ⟨δ₃, hδ₃, k₃⟩ := exists_radius_neg_of_deriv_deriv_neg
    (f := fun y => P.twoHostPathogenFitness y x₁₁ x₁₂ x₂) (twoHostPathogenFitness_self hβ) hg₂
    (by rw [deriv_deriv_twoHostPathogenFitness hα hβ₁ hβ₂]; exact h₃) c₃
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃),
    fun y h0 h => k₁ y h0 (h.trans_le (min_le_left _ _)),
    fun y h0 h => k₂ y h0 (h.trans_le ((min_le_right _ _).trans (min_le_left _ _))),
    fun y h0 h => k₃ y h0 (h.trans_le ((min_le_right _ _).trans (min_le_right _ _)))⟩

end ContinuouslyStable

end Params

end Domains.Biology.Ecology.HostPathogenCoevolution
