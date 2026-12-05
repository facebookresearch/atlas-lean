/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.HostPathogenCoevolution.Basic
public import Domains.Biology.Ecology.SingularStrategyClassificationLocalInvasion
public import Domains.Biology.Dynamics.PlanarStability
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
import MathlibExt.Analysis.ODE.LinearizedStabilityExistence
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Singular strategies of host–pathogen coevolution

In the host–pathogen model of `Domains.Biology.Ecology.HostPathogenCoevolution.Basic`, a rare
mutant host with resistance `y₁`, or a rare mutant pathogen with virulence `y₂`, in the resident
community at its endemic equilibrium `(S*, I*)` has invasion fitness

  `f₁(y₁; x₁, x₂) = b(y₁) - β(y₁ - x₂) I* - m(N*)`,
  `f₂(y₂; x₁, x₂) = β(x₁ - y₂) S* - α(y₂) - m(N*)`

(`Params.hostFitness`, `Params.pathogenFitness`), with selection gradients
`gᵢ = ∂fᵢ/∂yᵢ` at `yᵢ = xᵢ` (`Params.hostGradient`, `Params.pathogenGradient`, the
`fitnessGradient` of `Domains.Biology.Ecology.SingularStrategyClassificationBranchingPoint`).
With mutation probabilities `μᵢ` and mutational variances `σᵢ²`, the canonical equation is

  `dx₁/dτ = ½ μ₁ σ₁² S* g₁`,   `dx₂/dτ = ½ μ₂ σ₂² I* g₂`

(`Params.canonicalField`), with Jacobian `J` (`Params.canonicalJacobian`). At a singular
strategy (`g₁ = g₂ = 0`) with `R₀ > 1`, where `b`, `α` and `β` are twice continuously
differentiable, this module proves:

* `Params.continuouslyStable`: if `det J > 0`, `tr J < 0`,
  `∂²f₁/∂y₁² = b''(x₁) - β''(x₁ - x₂) I* < 0` and `∂²f₂/∂y₂² = β''(x₁ - x₂) S* - α''(x₂) < 0`,
  then `J` is Hurwitz (convergence stability), every solution of the canonical equation that
  starts near the singular strategy converges to it exponentially fast (and such solutions
  exist), and no nearby mutant host or pathogen can invade (evolutionary stability).
* `Params.hostBranching`, `Params.pathogenBranching`: if `det J > 0` and `tr J < 0`, the host
  fitness is locally convex in its own trait with the mutual-invasibility inequality
  `∂²f₁/∂x₁² + ∂²f₁/∂y₁² > 0`, and the pathogen fitness is locally concave in its own trait,
  then the canonical equation converges as above, every nearby mutant host invades, nearby host
  strategies on opposite sides of `x₁` invade each other, and no nearby mutant pathogen
  invades; and symmetrically for the pathogen.
* `Params.loss_of_convergenceStability`: if the Jacobian depends continuously on a parameter
  `p`, `det J > 0` at `p₀`, and `tr J` crosses `0` from negative to positive at `p₀`, then near
  `p₀` the eigenvalues of `J` form a non-real complex-conjugate pair with real part `tr J / 2`,
  `J` is Hurwitz before `p₀` and has an eigenvalue with positive real part after it.

## Implementation notes

Convergence stability is linear stability of the canonical equation: `J` is Hurwitz
(`Matrix.IsHurwitz`). For `2 × 2` matrices this is `tr J < 0 < det J`
(`MathlibExt.Biology.Dynamics.PlanarStability.isHurwitz_iff_trace_neg_and_det_pos`), and
Lyapunov's indirect method
(`MathlibExt.Analysis.ODE.LinearizedStability.exists_solution_and_decay_of_contDiffAt`)
turns it into local exponential stability of the canonical equation. The one-dimensional
invasion analysis of a trait with the other trait fixed uses
`Domains.Biology.Ecology.SingularStrategyClassification.uninvadable_of_syy_neg_and_invadable_of_syy_pos`
and `WantedExt.Biology.Ecology.SingularStrategyClassificationWanted.mutual_invasibility`, which
assume an invasion fitness of class `C²` on all of `ℝ²`; the local hypotheses here reach them
through a fitness that agrees with the given one near the singular strategy.

## References

* Y. Yang, C. Ma and J. Zu, *Coevolutionary dynamics of host-pathogen interaction with
  density-dependent mortality*, J. Math. Biol. 85 (2022), article 15, equations (5)–(18),
  Theorems 1 and 2, and §3.1.2. <https://doi.org/10.1007/s00285-022-01782-8>
-/

@[expose] public section

open Filter Set Real
open scoped Topology

namespace Domains.Biology.Ecology.HostPathogenCoevolution

open WantedExt.Biology.Ecology.SingularStrategyClassificationWanted
  (fitnessGradient sxx syy IsSingular mutual_invasibility)
open Domains.Biology.Ecology.SingularStrategyClassification
  (uninvadable_of_syy_neg_and_invadable_of_syy_pos)

namespace Params

variable (P : Params)

/-- **Invasion fitness of a mutant host.** The per-capita growth rate
`f₁(y₁; x₁, x₂) = b(y₁) - β(y₁ - x₂) I* - m(S* + I*)` of a rare mutant host with resistance
`y₁` in the resident community with traits `(x₁, x₂)` at `(S*(x₁, x₂), I*(x₁, x₂))`, with
`m(N) = m₀ + m₁ N`.

Source: Yang, Ma and Zu (2022), equation (5). -/
noncomputable def hostFitness (y₁ x₁ x₂ : ℝ) : ℝ :=
  P.b y₁ - P.β (y₁ - x₂) * P.endemicI x₁ x₂ - P.mortality (P.endemicS x₁ x₂ + P.endemicI x₁ x₂)

/-- **Invasion fitness of a mutant pathogen.** The per-capita growth rate
`f₂(y₂; x₁, x₂) = β(x₁ - y₂) S* - α(y₂) - m(S* + I*)` of a rare mutant pathogen with virulence
`y₂` in the resident community with traits `(x₁, x₂)` at `(S*(x₁, x₂), I*(x₁, x₂))`, with
`m(N) = m₀ + m₁ N`.

Source: Yang, Ma and Zu (2022), equation (6). -/
noncomputable def pathogenFitness (y₂ x₁ x₂ : ℝ) : ℝ :=
  P.β (x₁ - y₂) * P.endemicS x₁ x₂ - P.α y₂ - P.mortality (P.endemicS x₁ x₂ + P.endemicI x₁ x₂)

/-- **Selection gradient on host resistance.** `g₁(x₁, x₂) = ∂f₁/∂y₁` at `y₁ = x₁`: the
`fitnessGradient` of the host invasion fitness, the pathogen trait `x₂` held fixed (a derivative
that does not exist is read as `0`).

Source: Yang, Ma and Zu (2022), equation (7). -/
noncomputable def hostGradient (x₁ x₂ : ℝ) : ℝ :=
  fitnessGradient (fun x y => P.hostFitness y x x₂) x₁

/-- **Selection gradient on pathogen virulence.** `g₂(x₁, x₂) = ∂f₂/∂y₂` at `y₂ = x₂`: the
`fitnessGradient` of the pathogen invasion fitness, the host trait `x₁` held fixed (a derivative
that does not exist is read as `0`).

Source: Yang, Ma and Zu (2022), equation (7). -/
noncomputable def pathogenGradient (x₁ x₂ : ℝ) : ℝ :=
  fitnessGradient (fun x y => P.pathogenFitness y x₁ x) x₂

/-- **Canonical equation of host–pathogen coevolution.** The vector field
`(½ μ₁ σ₁² S* g₁, ½ μ₂ σ₂² I* g₂)` at the traits `x = (x₁, x₂)`, with mutation probabilities
`μ₁, μ₂` and mutational variances `σ₁², σ₂²`.

Source: Yang, Ma and Zu (2022), equations (8)–(9). -/
noncomputable def canonicalField (μ₁ σ₁ μ₂ σ₂ : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![1 / 2 * μ₁ * σ₁ ^ 2 * P.endemicS (x 0) (x 1) * P.hostGradient (x 0) (x 1),
    1 / 2 * μ₂ * σ₂ ^ 2 * P.endemicI (x 0) (x 1) * P.pathogenGradient (x 0) (x 1)]

/-- **Jacobian of the canonical equation.** The matrix of the Fréchet derivative of
`Params.canonicalField` at the traits `x` (the zero matrix where the field is not
differentiable).

Source: Yang, Ma and Zu (2022), §3.1.1. -/
noncomputable def canonicalJacobian (μ₁ σ₁ μ₂ σ₂ : ℝ) (x : Fin 2 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  LinearMap.toMatrix' (fderiv ℝ (P.canonicalField μ₁ σ₁ μ₂ σ₂) x).toLinearMap

/-! ### Invasion fitness: identities and derivatives -/

section Fitness

variable {P} {x₁ x₂ : ℝ}

-- A resident is neutral against itself: `f₁(x₁; x₁, x₂) = 0` and `f₂(x₂; x₁, x₂) = 0`.
theorem hostFitness_self (hβ : P.β (x₁ - x₂) ≠ 0) : P.hostFitness x₁ x₁ x₂ = 0 :=
  endemic_eq_susceptible hβ

theorem pathogenFitness_self (hβ : P.β (x₁ - x₂) ≠ 0) : P.pathogenFitness x₂ x₁ x₂ = 0 :=
  endemic_eq_infected hβ

theorem hasDerivAt_hostFitness {y : ℝ} (hb : DifferentiableAt ℝ P.b y)
    (hβ : DifferentiableAt ℝ P.β (y - x₂)) :
    HasDerivAt (fun y => P.hostFitness y x₁ x₂)
      (deriv P.b y - deriv P.β (y - x₂) * P.endemicI x₁ x₂) y := by
  have h1 : HasDerivAt (fun y => P.β (y - x₂)) (deriv P.β (y - x₂)) y := by
    exact hβ.hasDerivAt.comp_sub_const y x₂
  exact (hb.hasDerivAt.sub (h1.mul_const (P.endemicI x₁ x₂))).sub_const
    (P.mortality (P.endemicS x₁ x₂ + P.endemicI x₁ x₂))

theorem hasDerivAt_pathogenFitness {y : ℝ} (hα : DifferentiableAt ℝ P.α y)
    (hβ : DifferentiableAt ℝ P.β (x₁ - y)) :
    HasDerivAt (fun y => P.pathogenFitness y x₁ x₂)
      (-(deriv P.β (x₁ - y) * P.endemicS x₁ x₂) - deriv P.α y) y := by
  have h1 : HasDerivAt (fun y => P.β (x₁ - y)) (-deriv P.β (x₁ - y)) y := by
    exact hβ.hasDerivAt.comp_const_sub x₁ y
  have := ((h1.mul_const (P.endemicS x₁ x₂)).sub hα.hasDerivAt).sub_const
    (P.mortality (P.endemicS x₁ x₂ + P.endemicI x₁ x₂))
  exact this.congr_deriv (by ring)

/-- The selection gradients: `g₁ = b'(x₁) - β'(x₁ - x₂) I*` and `g₂ = -β'(x₁ - x₂) S* - α'(x₂)`,
where the derivatives exist. -/
theorem hostGradient_eq (hb : DifferentiableAt ℝ P.b x₁)
    (hβ : DifferentiableAt ℝ P.β (x₁ - x₂)) :
    P.hostGradient x₁ x₂ = deriv P.b x₁ - deriv P.β (x₁ - x₂) * P.endemicI x₁ x₂ :=
  (hasDerivAt_hostFitness hb hβ).deriv

theorem pathogenGradient_eq (hα : DifferentiableAt ℝ P.α x₂)
    (hβ : DifferentiableAt ℝ P.β (x₁ - x₂)) :
    P.pathogenGradient x₁ x₂ = -(deriv P.β (x₁ - x₂) * P.endemicS x₁ x₂) - deriv P.α x₂ :=
  (hasDerivAt_pathogenFitness hα hβ).deriv

-- Second derivatives in the mutant traits:
-- `∂²f₁/∂y₁² = b''(x₁) - β''(x₁ - x₂) I*` and `∂²f₂/∂y₂² = β''(x₁ - x₂) S* - α''(x₂)`.
theorem syy_hostFitness (hb : ContDiffAt ℝ 2 P.b x₁) (hβ : ContDiffAt ℝ 2 P.β (x₁ - x₂)) :
    syy (fun x y => P.hostFitness y x x₂) x₁ x₁ =
      deriv (deriv P.b) x₁ - deriv (deriv P.β) (x₁ - x₂) * P.endemicI x₁ x₂ := by
  have hb' := hb.eventually (by simp)
  have hβ' : ∀ᶠ y in 𝓝 x₁, ContDiffAt ℝ 2 P.β (y - x₂) :=
    ((continuous_sub_right x₂).tendsto x₁).eventually (hβ.eventually (by simp))
  have heq : (fun y => deriv (fun y' => P.hostFitness y' x₁ x₂) y) =ᶠ[𝓝 x₁]
      fun y => deriv P.b y - deriv P.β (y - x₂) * P.endemicI x₁ x₂ := by
    filter_upwards [hb', hβ'] with y h1 h2
    exact (hasDerivAt_hostFitness (h1.differentiableAt (by simp))
      (h2.differentiableAt (by simp))).deriv
  change deriv (fun y => deriv (fun y' => P.hostFitness y' x₁ x₂) y) x₁ = _
  rw [heq.deriv_eq]
  have d1 : DifferentiableAt ℝ (deriv P.b) x₁ :=
    (hb.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)
  have d2 : DifferentiableAt ℝ (deriv P.β) (x₁ - x₂) :=
    (hβ.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)
  have h2 : HasDerivAt (fun y => deriv P.β (y - x₂)) (deriv (deriv P.β) (x₁ - x₂)) x₁ := by
    exact d2.hasDerivAt.comp_sub_const x₁ x₂
  exact (d1.hasDerivAt.sub (h2.mul_const (P.endemicI x₁ x₂))).deriv

theorem syy_pathogenFitness (hα : ContDiffAt ℝ 2 P.α x₂) (hβ : ContDiffAt ℝ 2 P.β (x₁ - x₂)) :
    syy (fun x y => P.pathogenFitness y x₁ x) x₂ x₂ =
      deriv (deriv P.β) (x₁ - x₂) * P.endemicS x₁ x₂ - deriv (deriv P.α) x₂ := by
  have hα' := hα.eventually (by simp)
  have hβ' : ∀ᶠ y in 𝓝 x₂, ContDiffAt ℝ 2 P.β (x₁ - y) :=
    ((continuous_sub_left x₁).tendsto x₂).eventually (hβ.eventually (by simp))
  have heq : (fun y => deriv (fun y' => P.pathogenFitness y' x₁ x₂) y) =ᶠ[𝓝 x₂]
      fun y => -(deriv P.β (x₁ - y) * P.endemicS x₁ x₂) - deriv P.α y := by
    filter_upwards [hα', hβ'] with y h1 h2
    exact (hasDerivAt_pathogenFitness (h1.differentiableAt (by simp))
      (h2.differentiableAt (by simp))).deriv
  change deriv (fun y => deriv (fun y' => P.pathogenFitness y' x₁ x₂) y) x₂ = _
  rw [heq.deriv_eq]
  have d1 : DifferentiableAt ℝ (deriv P.α) x₂ :=
    (hα.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)
  have d2 : DifferentiableAt ℝ (deriv P.β) (x₁ - x₂) :=
    (hβ.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)
  have h2 : HasDerivAt (fun y => deriv P.β (x₁ - y)) (-deriv (deriv P.β) (x₁ - x₂)) x₂ := by
    exact d2.hasDerivAt.comp_const_sub x₁ x₂
  exact ((h2.mul_const (P.endemicS x₁ x₂)).neg.sub d1.hasDerivAt).deriv.trans (by ring)

end Fitness

/-! ### Regularity -/

section Regularity

variable {P} {x₁ x₂ : ℝ} {n : WithTop ℕ∞}

theorem contDiffAt_endemicS (hb : ContDiffAt ℝ n P.b x₁) (hα : ContDiffAt ℝ n P.α x₂)
    (hβ : ContDiffAt ℝ n P.β (x₁ - x₂)) (hβ0 : P.β (x₁ - x₂) ≠ 0) :
    ContDiffAt ℝ n (fun p : ℝ × ℝ => P.endemicS p.1 p.2) (x₁, x₂) := by
  have b' : ContDiffAt ℝ n (fun p : ℝ × ℝ => P.b p.1) (x₁, x₂) := hb.comp _ contDiffAt_fst
  have a' : ContDiffAt ℝ n (fun p : ℝ × ℝ => P.α p.2) (x₁, x₂) := hα.comp _ contDiffAt_snd
  have c' : ContDiffAt ℝ n (fun p : ℝ × ℝ => P.β (p.1 - p.2)) (x₁, x₂) :=
    hβ.comp (x₁, x₂) (contDiffAt_fst.sub contDiffAt_snd)
  exact ((((b'.add a').mul contDiffAt_const).add ((contDiffAt_const.add a').mul c')).div
    (c'.pow 2) (pow_ne_zero 2 hβ0))

theorem contDiffAt_endemicI (hb : ContDiffAt ℝ n P.b x₁) (hα : ContDiffAt ℝ n P.α x₂)
    (hβ : ContDiffAt ℝ n P.β (x₁ - x₂)) (hβ0 : P.β (x₁ - x₂) ≠ 0) :
    ContDiffAt ℝ n (fun p : ℝ × ℝ => P.endemicI p.1 p.2) (x₁, x₂) := by
  have b' : ContDiffAt ℝ n (fun p : ℝ × ℝ => P.b p.1) (x₁, x₂) := hb.comp _ contDiffAt_fst
  have a' : ContDiffAt ℝ n (fun p : ℝ × ℝ => P.α p.2) (x₁, x₂) := hα.comp _ contDiffAt_snd
  have c' : ContDiffAt ℝ n (fun p : ℝ × ℝ => P.β (p.1 - p.2)) (x₁, x₂) :=
    hβ.comp (x₁, x₂) (contDiffAt_fst.sub contDiffAt_snd)
  exact (((c'.mul (b'.sub contDiffAt_const)).sub ((b'.add a').mul contDiffAt_const)).div
    (c'.pow 2) (pow_ne_zero 2 hβ0))

-- The host invasion fitness, as a function of the resident and mutant host traits with the
-- pathogen trait fixed, is `C²` near `(x₁, x₁)`.
theorem contDiffAt_hostFitness (hb : ContDiffAt ℝ n P.b x₁) (hα : ContDiffAt ℝ n P.α x₂)
    (hβ : ContDiffAt ℝ n P.β (x₁ - x₂)) (hβ0 : P.β (x₁ - x₂) ≠ 0) :
    ContDiffAt ℝ n (fun p : ℝ × ℝ => P.hostFitness p.2 p.1 x₂) (x₁, x₁) := by
  have hS := (contDiffAt_endemicS hb hα hβ hβ0).comp (x₁, x₁)
    (contDiffAt_fst.prodMk contDiffAt_const : ContDiffAt ℝ n (fun p : ℝ × ℝ => (p.1, x₂))
      (x₁, x₁))
  have hI := (contDiffAt_endemicI hb hα hβ hβ0).comp (x₁, x₁)
    (contDiffAt_fst.prodMk contDiffAt_const : ContDiffAt ℝ n (fun p : ℝ × ℝ => (p.1, x₂))
      (x₁, x₁))
  have b' : ContDiffAt ℝ n (fun p : ℝ × ℝ => P.b p.2) (x₁, x₁) := hb.comp _ contDiffAt_snd
  have c' : ContDiffAt ℝ n (fun p : ℝ × ℝ => P.β (p.2 - x₂)) (x₁, x₁) :=
    hβ.comp (x₁, x₁) (contDiffAt_snd.sub contDiffAt_const)
  exact (b'.sub (c'.mul hI)).sub (contDiffAt_const.add (contDiffAt_const.mul (hS.add hI)))

-- Likewise for the pathogen invasion fitness, with the host trait fixed, near `(x₂, x₂)`.
theorem contDiffAt_pathogenFitness (hb : ContDiffAt ℝ n P.b x₁) (hα : ContDiffAt ℝ n P.α x₂)
    (hβ : ContDiffAt ℝ n P.β (x₁ - x₂)) (hβ0 : P.β (x₁ - x₂) ≠ 0) :
    ContDiffAt ℝ n (fun p : ℝ × ℝ => P.pathogenFitness p.2 x₁ p.1) (x₂, x₂) := by
  have hS := (contDiffAt_endemicS hb hα hβ hβ0).comp (x₂, x₂)
    (contDiffAt_const.prodMk contDiffAt_fst : ContDiffAt ℝ n (fun p : ℝ × ℝ => (x₁, p.1))
      (x₂, x₂))
  have hI := (contDiffAt_endemicI hb hα hβ hβ0).comp (x₂, x₂)
    (contDiffAt_const.prodMk contDiffAt_fst : ContDiffAt ℝ n (fun p : ℝ × ℝ => (x₁, p.1))
      (x₂, x₂))
  have a' : ContDiffAt ℝ n (fun p : ℝ × ℝ => P.α p.2) (x₂, x₂) := hα.comp _ contDiffAt_snd
  have c' : ContDiffAt ℝ n (fun p : ℝ × ℝ => P.β (x₁ - p.2)) (x₂, x₂) :=
    hβ.comp (x₂, x₂) (contDiffAt_const.sub contDiffAt_snd)
  exact ((c'.mul hS).sub a').sub (contDiffAt_const.add (contDiffAt_const.mul (hS.add hI)))

end Regularity

/-! ### The one-dimensional invasion analysis under local hypotheses -/

section Localize

-- A fitness that is `C²` near `(x*, x*)`, vanishes on the diagonal near `x*` and has zero
-- gradient at `x*` agrees, near `(x*, x*)`, with a fitness satisfying `IsSingular`: compose it
-- with a smooth map that is the identity near `x*` and stays close to `x*`.
private theorem exists_isSingular_eq {s : ℝ → ℝ → ℝ} {xs : ℝ}
    (hs : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => s p.1 p.2) (xs, xs))
    (hdiag : ∀ᶠ x in 𝓝 xs, s x x = 0) (hgrad : fitnessGradient s xs = 0) :
    ∃ s' : ℝ → ℝ → ℝ, IsSingular s' xs ∧ ∃ r > 0, ∀ x y, |x - xs| < r → |y - xs| < r →
      s' x y = s x y := by
  obtain ⟨r, hr, hball⟩ : ∃ r > 0, ∀ x y, |x - xs| < r → |y - xs| < r →
      ContDiffAt ℝ 2 (fun p : ℝ × ℝ => s p.1 p.2) (x, y) ∧ s x x = 0 := by
    have h2 : ∀ᶠ p : ℝ × ℝ in 𝓝 (xs, xs),
        ContDiffAt ℝ 2 (fun p : ℝ × ℝ => s p.1 p.2) p ∧ s p.1 p.1 = 0 :=
      (hs.eventually (by simp)).and ((continuous_fst.tendsto (xs, xs)).eventually hdiag)
    obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.1 h2
    refine ⟨r, hr, fun x y hx hy => hr' ?_⟩
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt hx hy
  let ψ : ContDiffBump xs := ⟨r / 4, r / 2, by positivity, by linarith⟩
  let φ : ℝ → ℝ := fun x => xs + ψ x * (x - xs)
  have hφ : ContDiff ℝ 2 φ :=
    contDiff_const.add (ψ.contDiff.mul (contDiff_id.sub contDiff_const))
  have hφr : ∀ x, |φ x - xs| < r := by
    intro x
    have e : φ x - xs = ψ x * (x - xs) := by simp only [φ]; ring
    rw [e, abs_mul, abs_of_nonneg ψ.nonneg]
    by_cases hx : |x - xs| < r / 2
    · calc ψ x * |x - xs| ≤ 1 * |x - xs| :=
            mul_le_mul_of_nonneg_right ψ.le_one (abs_nonneg _)
        _ < r := by linarith
    · push Not at hx
      have h0 : ψ x = 0 := ψ.zero_of_le_dist (by
        change r / 2 ≤ dist x xs
        rw [Real.dist_eq]; exact hx)
      rw [h0, zero_mul]
      exact hr
  have hφid : ∀ x, |x - xs| ≤ r / 4 → φ x = x := by
    intro x hx
    have h1 : ψ x = 1 := ψ.one_of_mem_closedBall (by
      change x ∈ Metric.closedBall xs (r / 4)
      rw [Metric.mem_closedBall, Real.dist_eq]; exact hx)
    simp only [φ, h1, one_mul]
    ring
  refine ⟨fun x y => s (φ x) (φ y), ⟨?_, fun x => (hball (φ x) (φ x) (hφr x) (hφr x)).2, ?_⟩,
    r / 4, by positivity, fun x y hx hy => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro p
    exact (hball (φ p.1) (φ p.2) (hφr _) (hφr _)).1.comp p
      ((hφ.comp contDiff_fst).prodMk (hφ.comp contDiff_snd)).contDiffAt
  · have hxs : φ xs = xs := hφid xs (by simp only [sub_self, abs_zero]; positivity)
    have heq : (fun y => s (φ xs) (φ y)) =ᶠ[𝓝 xs] fun y => s xs y := by
      filter_upwards [Metric.ball_mem_nhds xs (by positivity : (0 : ℝ) < r / 4)] with y hy
      rw [Metric.mem_ball, Real.dist_eq] at hy
      rw [hxs, hφid y hy.le]
    simp only [fitnessGradient] at hgrad ⊢
    rw [heq.deriv_eq]
    exact hgrad
  · simp only [hφid x hx.le, hφid y hy.le]

-- Fitnesses that agree near `(x*, x*)` have the same second partial derivatives there.
private theorem sxx_syy_eq_of_eq {s s' : ℝ → ℝ → ℝ} {xs r : ℝ} (hr : 0 < r)
    (h : ∀ x y, |x - xs| < r → |y - xs| < r → s' x y = s x y) :
    sxx s' xs xs = sxx s xs xs ∧ syy s' xs xs = syy s xs xs := by
  have hxs : |xs - xs| < r := by simpa using hr
  constructor
  · simp only [sxx]
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Metric.ball_mem_nhds xs hr] with x hx
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with x' hx'
    rw [Metric.mem_ball, Real.dist_eq] at hx'
    exact h x' xs hx' hxs
  · simp only [syy]
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Metric.ball_mem_nhds xs hr] with y hy
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Metric.isOpen_ball.mem_nhds hy] with y' hy'
    rw [Metric.mem_ball, Real.dist_eq] at hy'
    exact h xs y' hxs hy'

-- The one-dimensional invasion analysis of `Domains.Biology.Ecology.SingularStrategyClassification`
-- under local hypotheses: uninvadability for `s_yy < 0`, invadability for `s_yy > 0`, and mutual
-- invasibility of `x* ∓ e` for `s_xx + s_yy > 0`.
private theorem local_invasion {s : ℝ → ℝ → ℝ} {xs : ℝ}
    (hs : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => s p.1 p.2) (xs, xs))
    (hdiag : ∀ᶠ x in 𝓝 xs, s x x = 0) (hgrad : fitnessGradient s xs = 0) :
    (syy s xs xs < 0 → ∃ δ > 0, ∀ y, 0 < |y - xs| → |y - xs| < δ → s xs y < 0) ∧
    (0 < syy s xs xs → ∃ δ > 0, ∀ y, 0 < |y - xs| → |y - xs| < δ → 0 < s xs y) ∧
    (0 < sxx s xs xs + syy s xs xs → ∃ δ > 0, ∀ e, 0 < e → e < δ →
        0 < s (xs - e) (xs + e) ∧ 0 < s (xs + e) (xs - e)) := by
  obtain ⟨s', hs', r, hr, heq⟩ := exists_isSingular_eq hs hdiag hgrad
  obtain ⟨hxx, hyy⟩ := sxx_syy_eq_of_eq hr heq
  obtain ⟨h1, h2⟩ := uninvadable_of_syy_neg_and_invadable_of_syy_pos hs'
  have h3 := (mutual_invasibility hs').1
  have hxs : |xs - xs| < r := by simpa using hr
  refine ⟨fun hneg => ?_, fun hpos => ?_, fun hsum => ?_⟩
  · obtain ⟨δ, hδ, hδ'⟩ := h1 (by rw [hyy]; exact hneg)
    refine ⟨min δ r, lt_min hδ hr, fun y hy0 hyδ => ?_⟩
    rw [← heq xs y hxs (hyδ.trans_le (min_le_right _ _))]
    exact hδ' y hy0 (hyδ.trans_le (min_le_left _ _))
  · obtain ⟨δ, hδ, hδ'⟩ := h2 (by rw [hyy]; exact hpos)
    refine ⟨min δ r, lt_min hδ hr, fun y hy0 hyδ => ?_⟩
    rw [← heq xs y hxs (hyδ.trans_le (min_le_right _ _))]
    exact hδ' y hy0 (hyδ.trans_le (min_le_left _ _))
  · obtain ⟨δ, hδ, hδ'⟩ := h3 (by rw [hxx, hyy]; exact hsum)
    refine ⟨min δ r, lt_min hδ hr, fun e he0 heδ => ?_⟩
    have her : e < r := heδ.trans_le (min_le_right _ _)
    have k1 : |xs - e - xs| < r := by rw [show xs - e - xs = -e by ring, abs_neg, abs_of_pos he0]; exact her
    have k2 : |xs + e - xs| < r := by rw [show xs + e - xs = e by ring, abs_of_pos he0]; exact her
    rw [← heq _ _ k1 k2, ← heq _ _ k2 k1]
    exact hδ' e he0 (heδ.trans_le (min_le_left _ _))

end Localize

/-! ### The canonical equation near a singular strategy -/

section Canonical

variable {P} {x₁ x₂ μ₁ σ₁ μ₂ σ₂ : ℝ}

private theorem eventually_contDiffAt_comp {f : ℝ → ℝ} {g : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ}
    (hg : Continuous g) (hf : ContDiffAt ℝ 2 f (g x)) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f (g y) :=
  (hg.tendsto x).eventually ((hf.eventually (by simp)).mono fun _ h => h.differentiableAt
    (by simp))

-- Near the singular strategy, the selection gradients are given by the derivative formulas.
private theorem eventually_hostGradient_eq (hb : ContDiffAt ℝ 2 P.b x₁)
    (hβ : ContDiffAt ℝ 2 P.β (x₁ - x₂)) :
    ∀ᶠ x : Fin 2 → ℝ in 𝓝 ![x₁, x₂], P.hostGradient (x 0) (x 1) =
      deriv P.b (x 0) - deriv P.β (x 0 - x 1) * P.endemicI (x 0) (x 1) := by
  filter_upwards [eventually_contDiffAt_comp (g := fun x : Fin 2 → ℝ => x 0)
      (continuous_apply 0) hb,
    eventually_contDiffAt_comp (g := fun x : Fin 2 → ℝ => x 0 - x 1)
      ((continuous_apply 0).sub (continuous_apply 1)) hβ] with x h1 h2
  exact hostGradient_eq h1 h2

private theorem eventually_pathogenGradient_eq (hα : ContDiffAt ℝ 2 P.α x₂)
    (hβ : ContDiffAt ℝ 2 P.β (x₁ - x₂)) :
    ∀ᶠ x : Fin 2 → ℝ in 𝓝 ![x₁, x₂], P.pathogenGradient (x 0) (x 1) =
      -(deriv P.β (x 0 - x 1) * P.endemicS (x 0) (x 1)) - deriv P.α (x 1) := by
  filter_upwards [eventually_contDiffAt_comp (g := fun x : Fin 2 → ℝ => x 1)
      (continuous_apply 1) hα,
    eventually_contDiffAt_comp (g := fun x : Fin 2 → ℝ => x 0 - x 1)
      ((continuous_apply 0).sub (continuous_apply 1)) hβ] with x h1 h2
  exact pathogenGradient_eq h1 h2

-- The canonical equation is `C¹` near the singular strategy.
theorem contDiffAt_canonicalField (hb : ContDiffAt ℝ 2 P.b x₁) (hα : ContDiffAt ℝ 2 P.α x₂)
    (hβ : ContDiffAt ℝ 2 P.β (x₁ - x₂)) (hβ0 : P.β (x₁ - x₂) ≠ 0) :
    ContDiffAt ℝ 1 (P.canonicalField μ₁ σ₁ μ₂ σ₂) ![x₁, x₂] := by
  have p0 : ContDiffAt ℝ 1 (fun x : Fin 2 → ℝ => x 0) ![x₁, x₂] :=
    contDiffAt_apply ℝ (fun _ : Fin 2 => ℝ) 0 _
  have p1 : ContDiffAt ℝ 1 (fun x : Fin 2 → ℝ => x 1) ![x₁, x₂] :=
    contDiffAt_apply ℝ (fun _ : Fin 2 => ℝ) 1 _
  have hpair : ContDiffAt ℝ 1 (fun x : Fin 2 → ℝ => (x 0, x 1)) ![x₁, x₂] := p0.prodMk p1
  have hb1 : ContDiffAt ℝ 1 P.b x₁ := hb.of_le (by norm_num)
  have hα1 : ContDiffAt ℝ 1 P.α x₂ := hα.of_le (by norm_num)
  have hβ1 : ContDiffAt ℝ 1 P.β (x₁ - x₂) := hβ.of_le (by norm_num)
  have hS : ContDiffAt ℝ 1 (fun x : Fin 2 → ℝ => P.endemicS (x 0) (x 1)) ![x₁, x₂] := by
    have := (contDiffAt_endemicS hb1 hα1 hβ1 hβ0).comp ![x₁, x₂] hpair
    exact this
  have hI : ContDiffAt ℝ 1 (fun x : Fin 2 → ℝ => P.endemicI (x 0) (x 1)) ![x₁, x₂] := by
    have := (contDiffAt_endemicI hb1 hα1 hβ1 hβ0).comp ![x₁, x₂] hpair
    exact this
  have hb' : ContDiffAt ℝ 1 (fun x : Fin 2 → ℝ => deriv P.b (x 0)) ![x₁, x₂] := by
    have := (hb.derivWithin (m := 1) (by norm_num)).comp ![x₁, x₂] p0
    exact this
  have hα' : ContDiffAt ℝ 1 (fun x : Fin 2 → ℝ => deriv P.α (x 1)) ![x₁, x₂] := by
    have := (hα.derivWithin (m := 1) (by norm_num)).comp ![x₁, x₂] p1
    exact this
  have hβ' : ContDiffAt ℝ 1 (fun x : Fin 2 → ℝ => deriv P.β (x 0 - x 1)) ![x₁, x₂] := by
    have := (hβ.derivWithin (m := 1) (by norm_num)).comp ![x₁, x₂] (p0.sub p1)
    exact this
  have hg₁ : ContDiffAt ℝ 1 (fun x : Fin 2 → ℝ => P.hostGradient (x 0) (x 1)) ![x₁, x₂] :=
    (hb'.sub (hβ'.mul hI)).congr_of_eventuallyEq (eventually_hostGradient_eq hb hβ)
  have hg₂ : ContDiffAt ℝ 1 (fun x : Fin 2 → ℝ => P.pathogenGradient (x 0) (x 1)) ![x₁, x₂] :=
    ((hβ'.mul hS).neg.sub hα').congr_of_eventuallyEq (eventually_pathogenGradient_eq hα hβ)
  refine contDiffAt_pi.2 fun i => ?_
  fin_cases i
  · exact (contDiffAt_const.mul hS).mul hg₁
  · exact (contDiffAt_const.mul hI).mul hg₂

theorem canonicalField_eq_zero (hg₁ : P.hostGradient x₁ x₂ = 0)
    (hg₂ : P.pathogenGradient x₁ x₂ = 0) :
    P.canonicalField μ₁ σ₁ μ₂ σ₂ ![x₁, x₂] = 0 := by
  ext i
  fin_cases i <;> simp [canonicalField, hg₁, hg₂]

theorem hasFDerivAt_canonicalField {x : Fin 2 → ℝ}
    (hC : ContDiffAt ℝ 1 (P.canonicalField μ₁ σ₁ μ₂ σ₂) x) :
    HasFDerivAt (P.canonicalField μ₁ σ₁ μ₂ σ₂)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (P.canonicalJacobian μ₁ σ₁ μ₂ σ₂ x)))
      x := by
  have h := (hC.differentiableAt (by norm_num)).hasFDerivAt
  convert h using 1
  ext v
  simp [canonicalJacobian, Matrix.toLin'_toMatrix']

-- Lyapunov's indirect method: if the Jacobian is Hurwitz at a singular strategy, every
-- solution of the canonical equation starting near it exists and converges to it
-- exponentially fast.
theorem canonical_decay (hb : ContDiffAt ℝ 2 P.b x₁) (hα : ContDiffAt ℝ 2 P.α x₂)
    (hβ : ContDiffAt ℝ 2 P.β (x₁ - x₂)) (hβ0 : P.β (x₁ - x₂) ≠ 0)
    (hg₁ : P.hostGradient x₁ x₂ = 0) (hg₂ : P.pathogenGradient x₁ x₂ = 0)
    (hJ : (P.canonicalJacobian μ₁ σ₁ μ₂ σ₂ ![x₁, x₂]).IsHurwitz) :
    ∃ δ C κ : ℝ, 0 < δ ∧ 0 < C ∧ 0 < κ ∧ ∀ x₀ : Fin 2 → ℝ, ‖x₀ - ![x₁, x₂]‖ < δ →
      (∃ x : ℝ → Fin 2 → ℝ, x 0 = x₀ ∧
        ∀ t, 0 ≤ t → HasDerivAt x (P.canonicalField μ₁ σ₁ μ₂ σ₂ (x t)) t) ∧
      ∀ x : ℝ → Fin 2 → ℝ, (∀ t, 0 ≤ t → HasDerivAt x (P.canonicalField μ₁ σ₁ μ₂ σ₂ (x t)) t) →
        x 0 = x₀ → ∀ t, 0 ≤ t → ‖x t - ![x₁, x₂]‖ ≤ C * exp (-(κ * t)) * ‖x₀ - ![x₁, x₂]‖ :=
  have hC := contDiffAt_canonicalField (μ₁ := μ₁) (σ₁ := σ₁) (μ₂ := μ₂) (σ₂ := σ₂) hb hα hβ hβ0
  MathlibExt.Analysis.ODE.LinearizedStability.exists_solution_and_decay_of_contDiffAt
    (canonicalField_eq_zero hg₁ hg₂) (hasFDerivAt_canonicalField hC) hJ hC

end Canonical

/-! ### Classification of singular strategies -/

section Classification

variable {P} {x₁ x₂ μ₁ σ₁ μ₂ σ₂ : ℝ}

-- The host fitness, as a function of resident and mutant host traits, satisfies the local
-- hypotheses of the one-dimensional invasion analysis at a singular strategy.
private theorem host_local_invasion (hb : ContDiffAt ℝ 2 P.b x₁) (hα : ContDiffAt ℝ 2 P.α x₂)
    (hβ : ContDiffAt ℝ 2 P.β (x₁ - x₂)) (hβ0 : 0 < P.β (x₁ - x₂))
    (hg₁ : P.hostGradient x₁ x₂ = 0) :
    let s := fun x y => P.hostFitness y x x₂
    (syy s x₁ x₁ < 0 → ∃ δ > 0, ∀ y, 0 < |y - x₁| → |y - x₁| < δ → s x₁ y < 0) ∧
    (0 < syy s x₁ x₁ → ∃ δ > 0, ∀ y, 0 < |y - x₁| → |y - x₁| < δ → 0 < s x₁ y) ∧
    (0 < sxx s x₁ x₁ + syy s x₁ x₁ → ∃ δ > 0, ∀ e, 0 < e → e < δ →
        0 < s (x₁ - e) (x₁ + e) ∧ 0 < s (x₁ + e) (x₁ - e)) :=
  local_invasion (s := fun x y => P.hostFitness y x x₂) (xs := x₁)
    (contDiffAt_hostFitness hb hα hβ hβ0.ne')
    (by
      have hc : ∀ᶠ x in 𝓝 x₁, 0 < P.β (x - x₂) :=
        ((continuous_sub_right x₂).tendsto x₁).eventually
          (hβ.continuousAt.eventually (lt_mem_nhds hβ0))
      filter_upwards [hc] with x hx
      exact hostFitness_self hx.ne')
    hg₁

private theorem pathogen_local_invasion (hb : ContDiffAt ℝ 2 P.b x₁)
    (hα : ContDiffAt ℝ 2 P.α x₂) (hβ : ContDiffAt ℝ 2 P.β (x₁ - x₂))
    (hβ0 : 0 < P.β (x₁ - x₂)) (hg₂ : P.pathogenGradient x₁ x₂ = 0) :
    let s := fun x y => P.pathogenFitness y x₁ x
    (syy s x₂ x₂ < 0 → ∃ δ > 0, ∀ y, 0 < |y - x₂| → |y - x₂| < δ → s x₂ y < 0) ∧
    (0 < syy s x₂ x₂ → ∃ δ > 0, ∀ y, 0 < |y - x₂| → |y - x₂| < δ → 0 < s x₂ y) ∧
    (0 < sxx s x₂ x₂ + syy s x₂ x₂ → ∃ δ > 0, ∀ e, 0 < e → e < δ →
        0 < s (x₂ - e) (x₂ + e) ∧ 0 < s (x₂ + e) (x₂ - e)) :=
  local_invasion (s := fun x y => P.pathogenFitness y x₁ x) (xs := x₂)
    (contDiffAt_pathogenFitness hb hα hβ hβ0.ne')
    (by
      have hc : ∀ᶠ x in 𝓝 x₂, 0 < P.β (x₁ - x) :=
        ((continuous_sub_left x₁).tendsto x₂).eventually
          (hβ.continuousAt.eventually (lt_mem_nhds hβ0))
      filter_upwards [hc] with x hx
      exact pathogenFitness_self hx.ne')
    hg₂

/-- **Continuously stable strategy of host–pathogen coevolution.** Let `b`, `α` and `β` be
twice continuously differentiable near `x₁`, `x₂` and `x₁ - x₂`, with `β(x₁ - x₂) > 0`, and let
`(x₁, x₂)` be a singular strategy, `g₁ = g₂ = 0`. If the Jacobian `J` of the canonical
equation there has `det J > 0` and `tr J < 0`, and `b''(x₁) - β''(x₁ - x₂) I* < 0` and
`β''(x₁ - x₂) S* - α''(x₂) < 0`, then:

* `J` is Hurwitz (the singular strategy is convergence stable);
* there are `δ, C, κ > 0` such that from every initial trait vector within `δ` of `(x₁, x₂)`
  the canonical equation has a solution on `[0, ∞)`, and every such solution satisfies
  `‖x(t) - (x₁, x₂)‖ ≤ C e^{-κ t} ‖x(0) - (x₁, x₂)‖` (sup norm);
* there is `δ > 0` such that every mutant host with `0 < |y₁ - x₁| < δ` has
  `f₁(y₁; x₁, x₂) < 0`, and every mutant pathogen with `0 < |y₂ - x₂| < δ` has
  `f₂(y₂; x₁, x₂) < 0` (the singular strategy is evolutionarily stable).

Yang, Ma and Zu's version (Theorem 1): the same conclusion, convergence stability and
evolutionary stability, for positive rates and `R₀ > 1`.

Source: Yang, Ma and Zu (2022), Theorem 1. -/
theorem continuouslyStable (hb : ContDiffAt ℝ 2 P.b x₁) (hα : ContDiffAt ℝ 2 P.α x₂)
    (hβ : ContDiffAt ℝ 2 P.β (x₁ - x₂)) (hβ0 : 0 < P.β (x₁ - x₂))
    (hg₁ : P.hostGradient x₁ x₂ = 0) (hg₂ : P.pathogenGradient x₁ x₂ = 0)
    (hdet : 0 < (P.canonicalJacobian μ₁ σ₁ μ₂ σ₂ ![x₁, x₂]).det)
    (htr : (P.canonicalJacobian μ₁ σ₁ μ₂ σ₂ ![x₁, x₂]).trace < 0)
    (h₁ : deriv (deriv P.b) x₁ - deriv (deriv P.β) (x₁ - x₂) * P.endemicI x₁ x₂ < 0)
    (h₂ : deriv (deriv P.β) (x₁ - x₂) * P.endemicS x₁ x₂ - deriv (deriv P.α) x₂ < 0) :
    (P.canonicalJacobian μ₁ σ₁ μ₂ σ₂ ![x₁, x₂]).IsHurwitz ∧
    (∃ δ C κ : ℝ, 0 < δ ∧ 0 < C ∧ 0 < κ ∧ ∀ x₀ : Fin 2 → ℝ, ‖x₀ - ![x₁, x₂]‖ < δ →
      (∃ x : ℝ → Fin 2 → ℝ, x 0 = x₀ ∧
        ∀ t, 0 ≤ t → HasDerivAt x (P.canonicalField μ₁ σ₁ μ₂ σ₂ (x t)) t) ∧
      ∀ x : ℝ → Fin 2 → ℝ, (∀ t, 0 ≤ t → HasDerivAt x (P.canonicalField μ₁ σ₁ μ₂ σ₂ (x t)) t) →
        x 0 = x₀ → ∀ t, 0 ≤ t → ‖x t - ![x₁, x₂]‖ ≤ C * exp (-(κ * t)) * ‖x₀ - ![x₁, x₂]‖) ∧
    ∃ δ > 0, (∀ y, 0 < |y - x₁| → |y - x₁| < δ → P.hostFitness y x₁ x₂ < 0) ∧
      ∀ y, 0 < |y - x₂| → |y - x₂| < δ → P.pathogenFitness y x₁ x₂ < 0 := by
  have hJ := (MathlibExt.Biology.Dynamics.PlanarStability.isHurwitz_iff_trace_neg_and_det_pos
    _).2 ⟨htr, hdet⟩
  refine ⟨hJ, canonical_decay hb hα hβ hβ0.ne' hg₁ hg₂ hJ, ?_⟩
  obtain ⟨δ₁, hδ₁, k₁⟩ := (host_local_invasion hb hα hβ hβ0 hg₁).1
    (by rw [syy_hostFitness hb hβ]; exact h₁)
  obtain ⟨δ₂, hδ₂, k₂⟩ := (pathogen_local_invasion hb hα hβ hβ0 hg₂).1
    (by rw [syy_pathogenFitness hα hβ]; exact h₂)
  exact ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y h0 h => k₁ y h0 (h.trans_le (min_le_left _ _)),
    fun y h0 h => k₂ y h0 (h.trans_le (min_le_right _ _))⟩

/-- **Evolutionary branching of host resistance.** Let `b`, `α` and `β` be twice continuously
differentiable near `x₁`, `x₂` and `x₁ - x₂`, with `β(x₁ - x₂) > 0`, and let `(x₁, x₂)` be a
singular strategy, `g₁ = g₂ = 0`, at which the Jacobian `J` of the canonical equation has
`det J > 0` and `tr J < 0`. Suppose the host fitness is locally convex in its own trait,
`∂²f₁/∂y₁² = b''(x₁) - β''(x₁ - x₂) I* > 0`, with the mutual-invasibility inequality
`∂²f₁/∂x₁² > -∂²f₁/∂y₁²` (the resident and mutant second derivatives of
`(x, y) ↦ f₁(y; x, x₂)` at `(x₁, x₁)`, `sxx` and `syy`), and the pathogen fitness is locally
concave in its own trait, `β''(x₁ - x₂) S* - α''(x₂) < 0`. Then `J` is Hurwitz, the canonical
equation converges to `(x₁, x₂)` from nearby as in `Params.continuouslyStable`, and there is
`δ > 0` such that every mutant host with `0 < |y₁ - x₁| < δ` invades,
`f₁(y₁; x₁, x₂) > 0`; for `0 < e < δ` the host strategies `x₁ - e` and `x₁ + e` invade each
other, `f₁(x₁ + e; x₁ - e, x₂) > 0` and `f₁(x₁ - e; x₁ + e, x₂) > 0`; and no mutant pathogen
with `0 < |y₂ - x₂| < δ` invades, `f₂(y₂; x₁, x₂) < 0`.

Yang, Ma and Zu's version (Theorem 2 (I)): under conditions (15), (16) and the second
condition of (11), with `det J > 0`, `tr J < 0`, positive rates and `R₀ > 1`, evolutionary
branching of host resistance occurs.

Source: Yang, Ma and Zu (2022), Theorem 2 (I) and conditions (15)–(16). -/
theorem hostBranching (hb : ContDiffAt ℝ 2 P.b x₁) (hα : ContDiffAt ℝ 2 P.α x₂)
    (hβ : ContDiffAt ℝ 2 P.β (x₁ - x₂)) (hβ0 : 0 < P.β (x₁ - x₂))
    (hg₁ : P.hostGradient x₁ x₂ = 0) (hg₂ : P.pathogenGradient x₁ x₂ = 0)
    (hdet : 0 < (P.canonicalJacobian μ₁ σ₁ μ₂ σ₂ ![x₁, x₂]).det)
    (htr : (P.canonicalJacobian μ₁ σ₁ μ₂ σ₂ ![x₁, x₂]).trace < 0)
    (h₁ : 0 < deriv (deriv P.b) x₁ - deriv (deriv P.β) (x₁ - x₂) * P.endemicI x₁ x₂)
    (hmut : -syy (fun x y => P.hostFitness y x x₂) x₁ x₁ <
      sxx (fun x y => P.hostFitness y x x₂) x₁ x₁)
    (h₂ : deriv (deriv P.β) (x₁ - x₂) * P.endemicS x₁ x₂ - deriv (deriv P.α) x₂ < 0) :
    (P.canonicalJacobian μ₁ σ₁ μ₂ σ₂ ![x₁, x₂]).IsHurwitz ∧
    (∃ δ C κ : ℝ, 0 < δ ∧ 0 < C ∧ 0 < κ ∧ ∀ x₀ : Fin 2 → ℝ, ‖x₀ - ![x₁, x₂]‖ < δ →
      (∃ x : ℝ → Fin 2 → ℝ, x 0 = x₀ ∧
        ∀ t, 0 ≤ t → HasDerivAt x (P.canonicalField μ₁ σ₁ μ₂ σ₂ (x t)) t) ∧
      ∀ x : ℝ → Fin 2 → ℝ, (∀ t, 0 ≤ t → HasDerivAt x (P.canonicalField μ₁ σ₁ μ₂ σ₂ (x t)) t) →
        x 0 = x₀ → ∀ t, 0 ≤ t → ‖x t - ![x₁, x₂]‖ ≤ C * exp (-(κ * t)) * ‖x₀ - ![x₁, x₂]‖) ∧
    ∃ δ > 0, (∀ y, 0 < |y - x₁| → |y - x₁| < δ → 0 < P.hostFitness y x₁ x₂) ∧
      (∀ e, 0 < e → e < δ →
        0 < P.hostFitness (x₁ + e) (x₁ - e) x₂ ∧ 0 < P.hostFitness (x₁ - e) (x₁ + e) x₂) ∧
      ∀ y, 0 < |y - x₂| → |y - x₂| < δ → P.pathogenFitness y x₁ x₂ < 0 := by
  have hJ := (MathlibExt.Biology.Dynamics.PlanarStability.isHurwitz_iff_trace_neg_and_det_pos
    _).2 ⟨htr, hdet⟩
  refine ⟨hJ, canonical_decay hb hα hβ hβ0.ne' hg₁ hg₂ hJ, ?_⟩
  have H := host_local_invasion hb hα hβ hβ0 hg₁
  obtain ⟨δ₁, hδ₁, k₁⟩ := H.2.1 (by rw [syy_hostFitness hb hβ]; exact h₁)
  obtain ⟨δ₃, hδ₃, k₃⟩ := H.2.2 (by linarith)
  obtain ⟨δ₂, hδ₂, k₂⟩ := (pathogen_local_invasion hb hα hβ hβ0 hg₂).1
    (by rw [syy_pathogenFitness hα hβ]; exact h₂)
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃),
    fun y h0 h => k₁ y h0 (h.trans_le (min_le_left _ _)), fun e he h => ?_,
    fun y h0 h => k₂ y h0 (h.trans_le ((min_le_right _ _).trans (min_le_left _ _)))⟩
  exact k₃ e he (h.trans_le ((min_le_right _ _).trans (min_le_right _ _)))

/-- **Evolutionary branching of pathogen virulence.** Let `b`, `α` and `β` be twice
continuously differentiable near `x₁`, `x₂` and `x₁ - x₂`, with `β(x₁ - x₂) > 0`, and let
`(x₁, x₂)` be a singular strategy, `g₁ = g₂ = 0`, at which the Jacobian `J` of the canonical
equation has `det J > 0` and `tr J < 0`. Suppose the pathogen fitness is locally convex in its
own trait, `∂²f₂/∂y₂² = β''(x₁ - x₂) S* - α''(x₂) > 0`, with the mutual-invasibility inequality
`∂²f₂/∂x₂² > -∂²f₂/∂y₂²` (the resident and mutant second derivatives of
`(x, y) ↦ f₂(y; x₁, x)` at `(x₂, x₂)`, `sxx` and `syy`), and the host fitness is locally concave
in its own trait, `b''(x₁) - β''(x₁ - x₂) I* < 0`. Then `J` is Hurwitz, the canonical equation
converges to `(x₁, x₂)` from nearby as in `Params.continuouslyStable`, and there is `δ > 0`
such that every mutant pathogen with `0 < |y₂ - x₂| < δ` invades, `f₂(y₂; x₁, x₂) > 0`; for
`0 < e < δ` the pathogen strategies `x₂ - e` and `x₂ + e` invade each other,
`f₂(x₂ + e; x₁, x₂ - e) > 0` and `f₂(x₂ - e; x₁, x₂ + e) > 0`; and no mutant host with
`0 < |y₁ - x₁| < δ` invades, `f₁(y₁; x₁, x₂) < 0`.

Yang, Ma and Zu's version (Theorem 2 (II)): under conditions (17), (18) and the first
condition of (11), with `det J > 0`, `tr J < 0`, positive rates and `R₀ > 1`, evolutionary
branching of pathogen virulence occurs.

Source: Yang, Ma and Zu (2022), Theorem 2 (II) and conditions (17)–(18). -/
theorem pathogenBranching (hb : ContDiffAt ℝ 2 P.b x₁) (hα : ContDiffAt ℝ 2 P.α x₂)
    (hβ : ContDiffAt ℝ 2 P.β (x₁ - x₂)) (hβ0 : 0 < P.β (x₁ - x₂))
    (hg₁ : P.hostGradient x₁ x₂ = 0) (hg₂ : P.pathogenGradient x₁ x₂ = 0)
    (hdet : 0 < (P.canonicalJacobian μ₁ σ₁ μ₂ σ₂ ![x₁, x₂]).det)
    (htr : (P.canonicalJacobian μ₁ σ₁ μ₂ σ₂ ![x₁, x₂]).trace < 0)
    (h₂ : 0 < deriv (deriv P.β) (x₁ - x₂) * P.endemicS x₁ x₂ - deriv (deriv P.α) x₂)
    (hmut : -syy (fun x y => P.pathogenFitness y x₁ x) x₂ x₂ <
      sxx (fun x y => P.pathogenFitness y x₁ x) x₂ x₂)
    (h₁ : deriv (deriv P.b) x₁ - deriv (deriv P.β) (x₁ - x₂) * P.endemicI x₁ x₂ < 0) :
    (P.canonicalJacobian μ₁ σ₁ μ₂ σ₂ ![x₁, x₂]).IsHurwitz ∧
    (∃ δ C κ : ℝ, 0 < δ ∧ 0 < C ∧ 0 < κ ∧ ∀ x₀ : Fin 2 → ℝ, ‖x₀ - ![x₁, x₂]‖ < δ →
      (∃ x : ℝ → Fin 2 → ℝ, x 0 = x₀ ∧
        ∀ t, 0 ≤ t → HasDerivAt x (P.canonicalField μ₁ σ₁ μ₂ σ₂ (x t)) t) ∧
      ∀ x : ℝ → Fin 2 → ℝ, (∀ t, 0 ≤ t → HasDerivAt x (P.canonicalField μ₁ σ₁ μ₂ σ₂ (x t)) t) →
        x 0 = x₀ → ∀ t, 0 ≤ t → ‖x t - ![x₁, x₂]‖ ≤ C * exp (-(κ * t)) * ‖x₀ - ![x₁, x₂]‖) ∧
    ∃ δ > 0, (∀ y, 0 < |y - x₂| → |y - x₂| < δ → 0 < P.pathogenFitness y x₁ x₂) ∧
      (∀ e, 0 < e → e < δ →
        0 < P.pathogenFitness (x₂ + e) x₁ (x₂ - e) ∧
          0 < P.pathogenFitness (x₂ - e) x₁ (x₂ + e)) ∧
      ∀ y, 0 < |y - x₁| → |y - x₁| < δ → P.hostFitness y x₁ x₂ < 0 := by
  have hJ := (MathlibExt.Biology.Dynamics.PlanarStability.isHurwitz_iff_trace_neg_and_det_pos
    _).2 ⟨htr, hdet⟩
  refine ⟨hJ, canonical_decay hb hα hβ hβ0.ne' hg₁ hg₂ hJ, ?_⟩
  have H := pathogen_local_invasion hb hα hβ hβ0 hg₂
  obtain ⟨δ₁, hδ₁, k₁⟩ := H.2.1 (by rw [syy_pathogenFitness hα hβ]; exact h₂)
  obtain ⟨δ₃, hδ₃, k₃⟩ := H.2.2 (by linarith)
  obtain ⟨δ₂, hδ₂, k₂⟩ := (host_local_invasion hb hα hβ hβ0 hg₁).1
    (by rw [syy_hostFitness hb hβ]; exact h₁)
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃),
    fun y h0 h => k₁ y h0 (h.trans_le (min_le_left _ _)), fun e he h => ?_,
    fun y h0 h => k₂ y h0 (h.trans_le ((min_le_right _ _).trans (min_le_left _ _)))⟩
  exact k₃ e he (h.trans_le ((min_le_right _ _).trans (min_le_right _ _)))

end Classification

/-! ### Invasion and replacement of a non-singular resident -/

section Replacement

/-- **An invading nearby mutant cannot be invaded back.** Let `s : ℝ → ℝ → ℝ` be an invasion
fitness, `s x y` the per-capita growth rate of a rare mutant `y` in a resident population `x`,
that is differentiable at `(x, x)`, vanishes on the diagonal near `x` (`s t t = 0`), and has
nonzero fitness gradient `∂s/∂y (x, x) ≠ 0`. Then there is `δ > 0` such that
`s x y * s y x < 0` whenever `0 < |y - x| < δ`: a nearby mutant that invades the resident cannot
be invaded by it.

Source: Yang, Ma and Zu (2022), proof of Proposition 2, equations (39)–(40). -/
theorem mul_neg_of_fitnessGradient_ne_zero {s : ℝ → ℝ → ℝ} {x : ℝ}
    (hs : DifferentiableAt ℝ (fun p : ℝ × ℝ => s p.1 p.2) (x, x))
    (hdiag : ∀ᶠ t in 𝓝 x, s t t = 0) (hD : fitnessGradient s x ≠ 0) :
    ∃ δ > 0, ∀ y, 0 < |y - x| → |y - x| < δ → s x y * s y x < 0 := by
  have hF := hs.hasFDerivAt
  set L := fderiv ℝ (fun p : ℝ × ℝ => s p.1 p.2) (x, x)
  have hy : HasDerivAt (fun y => s x y) (L (0, 1)) x :=
    hF.comp_hasDerivAt (f := fun y : ℝ => (x, y)) x
      ((hasDerivAt_const x x).prodMk (hasDerivAt_id x))
  have hr : HasDerivAt (fun t => s t x) (L (1, 0)) x :=
    hF.comp_hasDerivAt (f := fun t : ℝ => (t, x)) x
      ((hasDerivAt_id x).prodMk (hasDerivAt_const x x))
  have hd : HasDerivAt (fun t => s t t) (L (1, 1)) x :=
    hF.comp_hasDerivAt (f := fun t : ℝ => (t, t)) x ((hasDerivAt_id x).prodMk (hasDerivAt_id x))
  have hd0 : HasDerivAt (fun t => s t t) 0 x :=
    (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq (hdiag.mono fun t ht => ht)
  have h11 : L (1, 1) = 0 := hd.unique hd0
  have hsplit : L (1, 0) = -L (0, 1) := by
    have e : ((1 : ℝ), (1 : ℝ)) = (1, 0) + (0, 1) := by ext <;> simp
    rw [e, map_add] at h11
    linarith
  have hD' : L (0, 1) ≠ 0 := by
    have : fitnessGradient s x = L (0, 1) := hy.deriv
    rwa [this] at hD
  have hsx : s x x = 0 := hdiag.self_of_nhds
  have hneg : L (0, 1) * L (1, 0) < 0 := by
    rw [hsplit]
    have := pow_pos (abs_pos.2 hD') 2
    rw [sq_abs] at this
    nlinarith
  have hlim := (hasDerivAt_iff_tendsto_slope.1 hy).mul (hasDerivAt_iff_tendsto_slope.1 hr)
  have hev := hlim.eventually (gt_mem_nhds hneg)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hδ'⟩ := hev
  refine ⟨δ, hδ, fun y hy0 hyδ => ?_⟩
  have hne : y ≠ x := fun h => by simp [h] at hy0
  have h1 := hδ' (by rwa [Real.dist_eq]) hne
  simp only [slope_def_field, hsx, sub_zero] at h1
  have hyx : y - x ≠ 0 := sub_ne_zero.2 hne
  have e : s x y * s y x = s x y / (y - x) * (s y x / (y - x)) * (y - x) ^ 2 := by
    field_simp
  rw [e]
  exact mul_neg_of_neg_of_pos h1 (by positivity)

end Replacement

/-! ### Loss of convergence stability -/

section Hopf

open MathlibExt.Biology.Dynamics.PlanarStability

-- For a real `2 × 2` matrix with `(tr M)² < 4 det M`, the complex eigenvalues are a non-real
-- conjugate pair with real part `tr M / 2`.
theorem spectrum_eq_conjPair {M : Matrix (Fin 2) (Fin 2) ℝ} (h : M.trace ^ 2 < 4 * M.det) :
    ∃ z : ℂ, z.im ≠ 0 ∧ z.re = M.trace / 2 ∧
      ∀ w : ℂ, w ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)) ↔ w = z ∨ w = starRingEnd ℂ z := by
  set τ := M.trace
  set Δ := M.det
  have hd : 0 < Δ - τ ^ 2 / 4 := by linarith
  set σ := Real.sqrt (Δ - τ ^ 2 / 4)
  have hσ : 0 < σ := Real.sqrt_pos.2 hd
  have hσ2 : σ ^ 2 = Δ - τ ^ 2 / 4 := Real.sq_sqrt hd.le
  have hroot : ∀ w : ℂ, IsCharRoot τ Δ w ↔ w.re = τ / 2 ∧ w.im ^ 2 = σ ^ 2 := by
    intro w
    constructor
    · intro hw
      obtain ⟨h1, h2⟩ := hw.re_im
      have him := hw.im_ne_zero h
      have hre : w.re = τ / 2 := by
        have := (mul_eq_zero.1 h2).resolve_left him
        linarith
      refine ⟨hre, ?_⟩
      rw [hre] at h1
      rw [hσ2]
      linarith
    · rintro ⟨hre, him⟩
      apply Complex.ext
      · simp only [Complex.add_re, Complex.sub_re, pow_two, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.zero_re]
        rw [hre, ← pow_two w.im, him, hσ2]
        ring
      · simp only [Complex.add_im, Complex.sub_im, pow_two, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.zero_im]
        rw [hre]
        ring
  refine ⟨⟨τ / 2, σ⟩, hσ.ne', rfl, fun w => ?_⟩
  rw [mem_spectrum_iff_isCharRoot, hroot]
  constructor
  · rintro ⟨hre, him⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 him with h1 | h1
    · left
      exact Complex.ext hre h1
    · right
      exact Complex.ext (by simpa using hre) (by simpa using h1)
  · rintro (rfl | rfl)
    · exact ⟨rfl, rfl⟩
    · exact ⟨by simp, by simp⟩

/-- **Loss of convergence stability through a complex-conjugate pair of eigenvalues.** Let
`J p` be real `2 × 2` matrices depending on a parameter `p` (for host–pathogen coevolution, the
Jacobian `Params.canonicalJacobian` of the canonical equation at a singular strategy), with
`p ↦ J p` continuous at `p₀`, `det J p₀ > 0`, and `tr J p` crossing `0` from negative to
positive at `p₀`: `tr J p < 0` for `p < p₀` near `p₀`, `tr J p₀ = 0`, and `tr J p > 0` for
`p > p₀` near `p₀`. Then:

* for `p` near `p₀`, the complex eigenvalues of `J p` are a non-real complex-conjugate pair
  `z, z̄` with real part `tr J p / 2`, which is negative before `p₀`, `0` at `p₀` and positive
  after it, so the pair crosses the imaginary axis at `p₀`;
* `J p` is Hurwitz for `p < p₀` near `p₀`, and for `p > p₀` near `p₀` it is not, having an
  eigenvalue with positive real part;
* at `p₀` every eigenvalue is purely imaginary and nonzero.

Yang, Ma and Zu's version: if the singular strategy becomes unstable as a parameter varies,
the canonical equation may undergo a Hopf bifurcation; they illustrate evolutionary cycling
numerically and prove no cycle.

Source: Yang, Ma and Zu (2022), §3.1.2. -/
theorem loss_of_convergenceStability {J : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {p₀ : ℝ}
    (hJ : ContinuousAt J p₀) (hdet : 0 < (J p₀).det) (htr : (J p₀).trace = 0)
    (hneg : ∀ᶠ p in 𝓝[<] p₀, (J p).trace < 0) (hpos : ∀ᶠ p in 𝓝[>] p₀, 0 < (J p).trace) :
    (∀ᶠ p in 𝓝 p₀, ∃ z : ℂ, z.im ≠ 0 ∧ z.re = (J p).trace / 2 ∧
        ∀ w : ℂ, w ∈ spectrum ℂ ((J p).map (algebraMap ℝ ℂ)) ↔ w = z ∨ w = starRingEnd ℂ z) ∧
      (∀ᶠ p in 𝓝[<] p₀, (J p).IsHurwitz) ∧
      (∀ᶠ p in 𝓝[>] p₀, ¬ (J p).IsHurwitz ∧
        ∃ w ∈ spectrum ℂ ((J p).map (algebraMap ℝ ℂ)), 0 < w.re) ∧
      ∀ w ∈ spectrum ℂ ((J p₀).map (algebraMap ℝ ℂ)), w.re = 0 ∧ w.im ≠ 0 := by
  have htrc : ContinuousAt (fun p => (J p).trace) p₀ :=
    (continuous_id.matrix_trace).continuousAt.comp hJ
  have hdetc : ContinuousAt (fun p => (J p).det) p₀ :=
    (continuous_id.matrix_det).continuousAt.comp hJ
  have hdisc : ∀ᶠ p in 𝓝 p₀, (J p).trace ^ 2 < 4 * (J p).det := by
    have hc : ContinuousAt (fun p => 4 * (J p).det - (J p).trace ^ 2) p₀ :=
      (continuousAt_const.mul hdetc).sub (htrc.pow 2)
    have h0 : 0 < 4 * (J p₀).det - (J p₀).trace ^ 2 := by rw [htr]; linarith
    filter_upwards [hc.eventually (lt_mem_nhds h0)] with p hp
    linarith
  have hdetpos : ∀ᶠ p in 𝓝 p₀, 0 < (J p).det := hdetc.eventually (lt_mem_nhds hdet)
  refine ⟨hdisc.mono fun p hp => spectrum_eq_conjPair hp, ?_, ?_, fun w hw => ?_⟩
  · filter_upwards [hneg, nhdsWithin_le_nhds hdetpos] with p h1 h2
    exact (isHurwitz_iff_trace_neg_and_det_pos _).2 ⟨h1, h2⟩
  · filter_upwards [hpos] with p h1
    refine ⟨fun hH => ?_, (exists_spectrum_re_pos_iff _).2 (Or.inl h1)⟩
    have := ((isHurwitz_iff_trace_neg_and_det_pos _).1 hH).1
    linarith
  · rw [mem_spectrum_iff_isCharRoot] at hw
    exact ⟨hw.re_eq_zero htr hdet, hw.im_ne_zero (by rw [htr]; linarith)⟩

end Hopf

end Params

end Domains.Biology.Ecology.HostPathogenCoevolution
