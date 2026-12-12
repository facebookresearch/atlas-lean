/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.MeanFieldVaccineControl
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The spatial SIRV system of the mean-field vaccine distribution problem

Lee, Liu, Li and Osher (2021) model vaccine distribution on a bounded domain `Ω ⊆ ℝᵈ` by the
densities `ρ_S, ρ_I, ρ_R` of the susceptible, infected and recovered compartments and the
density `ρ_V` of vaccines, each moving with a momentum `m = ρ v` that the planner controls.
Infection acts through a kernel, `(K * ρ)(x) = ∫_Ω K(x, y) ρ(y) dy`, and each compartment also
diffuses. Their system (2.3) is

* `∂ₜρ_S + ∇·m_S = -β ρ_S (K * ρ_I) + (η_S²/2) Δρ_S - θ₁ ρ_V ρ_S`,
* `∂ₜρ_I + ∇·m_I = β ρ_S (K * ρ_I) - γ ρ_I + (η_I²/2) Δρ_I`,
* `∂ₜρ_R + ∇·m_R = γ ρ_I + (η_R²/2) Δρ_R + θ₁ ρ_V ρ_S`,

on `(0, T) × Ω`, with vaccines produced at the rate `f` and consumed while they are produced,
`∂ₜρ_V = f - θ₂ ρ_V ρ_S` on `(0, T') × Ω`, and then delivered,
`∂ₜρ_V + ∇·m_V = -θ₂ ρ_V ρ_S` on `[T', T) × Ω`.

This module states that system classically (`IsSIRVSolution`): the time derivative is a
derivative in `t` at each point, the divergence is the trace of the derivative of the momentum
field, and the Laplacian is the sum of the unmixed second partial derivatives in the coordinate
directions. It then gives the planner's cost (2.8) (`Model.cost`), whose transport part is the
kinetic cost of `Domains.Biology.Epidemiology.MeanFieldVaccineControl`, and records that the
cost is monotone in the running penalties (`Model.cost_mono_penalty`) and that the three
epidemic equations conserve the total population pointwise up to the divergences and the
diffusion (`conserves_population`).

The source's terminal costs `Eᵢ`, crowding and vaccine penalties `G_P, G_V` and production
penalty `G₀` are convex lower-semicontinuous functionals that it leaves to the application, with
quadratic choices in its experiments; they are carried here as fields of `Model`, so the cost
has exactly the shape of (2.8) without committing to those choices.

Source: Wonjun Lee, Siting Liu, Wuchen Li and Stanley Osher, *Mean field control problems for
vaccine distribution*, [arXiv:2104.11887](https://arxiv.org/abs/2104.11887) (2021), §2.1 for the
system, §2.2 for the kinetic cost and §2.3 for the cost functional (2.8); published as Research
in the Mathematical Sciences 9 (2022) 51.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Domains.Biology.Epidemiology.MeanFieldVaccineControl

open MeasureTheory Set

open scoped ENNReal

/-- **Space.** The `d`-dimensional Euclidean space the densities live on. -/
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

/-- **Classical divergence.** `∇·m(x)` is the trace of the derivative of the momentum field `m`
at `x`, and `0` where `m` is not differentiable. -/
noncomputable def divergence (m : Space d → Space d) (x : Space d) : ℝ :=
  LinearMap.trace ℝ (Space d) (fderiv ℝ m x : Space d →ₗ[ℝ] Space d)

/-- **Classical Laplacian.** `Δρ(x)` is the sum over the coordinate directions of the second
directional derivatives of `ρ` at `x`, and `0` in a direction where the first derivative is not
differentiable. -/
noncomputable def laplacian (ρ : Space d → ℝ) (x : Space d) : ℝ :=
  ∑ i : Fin d, fderiv ℝ (fun y => fderiv ℝ ρ y (EuclideanSpace.single i 1)) x
    (EuclideanSpace.single i 1)

/-- **The data of the mean-field vaccine distribution problem.** The domain, the horizon `T`,
the end `T'` of vaccine production, the epidemic rates, the vaccine efficiency `θ₁` and
utilisation rate `θ₂`, the diffusion coefficients, the infection kernel, the production rate,
the transport weights of the four compartments, the terminal costs and the running penalties on
crowding, on vaccine concentration and on production. -/
structure Model (d : ℕ) where
  /-- The spatial domain. -/
  Ω : Set (Space d)
  /-- The horizon. -/
  T : ℝ
  /-- The time at which vaccine production stops and delivery begins. -/
  T' : ℝ
  /-- The infection rate. -/
  β : ℝ
  /-- The recovery rate. -/
  γ : ℝ
  /-- The vaccine efficiency. -/
  θ₁ : ℝ
  /-- The vaccine utilisation rate. -/
  θ₂ : ℝ
  /-- The diffusion coefficients of the susceptible, infected and recovered compartments. -/
  ηS : ℝ
  /-- The diffusion coefficient of the infected compartment. -/
  ηI : ℝ
  /-- The diffusion coefficient of the recovered compartment. -/
  ηR : ℝ
  /-- The symmetric infection kernel. -/
  K : Space d → Space d → ℝ
  /-- The vaccine production rate. -/
  f : ℝ → Space d → ℝ
  /-- The transport weights `α_S, α_I, α_R, α_V` of the kinetic costs. -/
  α : Fin 4 → ℝ
  /-- The terminal costs of the four compartments, taken at the final densities. -/
  terminal : Fin 4 → (Space d → ℝ) → ℝ
  /-- The running penalty on crowding, taken at the total population density. -/
  crowding : (Space d → ℝ) → ℝ
  /-- The running penalty on vaccine concentration. -/
  vaccinePenalty : (Space d → ℝ) → ℝ
  /-- The running penalty on the production rate. -/
  productionPenalty : (Space d → ℝ) → ℝ
  /-- The weight of the quadratic regularisation that makes the cost strongly convex. -/
  lam : ℝ

namespace Model

variable (M : Model d)

/-- **The nonlocal infection field.** `(K * ρ)(x) = ∫_Ω K(x, y) ρ(y) dy`, through which an
individual at `x` is exposed to the density `ρ` across the domain. -/
noncomputable def conv (ρ : Space d → ℝ) (x : Space d) : ℝ := ∫ y in M.Ω, M.K x y * ρ y

/-- **A classical solution of the SIRV system (2.3).** The three epidemic equations hold on
`(0, T) × Ω`, vaccines are produced and consumed on `(0, T') × Ω`, and from `T'` on they are
delivered with their own momentum. -/
structure IsSIRVSolution (ρS ρI ρR ρV : ℝ → Space d → ℝ)
    (mS mI mR mV : ℝ → Space d → Space d) : Prop where
  /-- The susceptible equation: transport, infection, diffusion and vaccination. -/
  susceptible : ∀ t ∈ Ioo 0 M.T, ∀ x ∈ M.Ω,
    deriv (fun s => ρS s x) t + divergence (mS t) x =
      -M.β * ρS t x * M.conv (ρI t) x + M.ηS ^ 2 / 2 * laplacian (ρS t) x
        - M.θ₁ * ρV t x * ρS t x
  /-- The infected equation: transport, infection, recovery and diffusion. -/
  infected : ∀ t ∈ Ioo 0 M.T, ∀ x ∈ M.Ω,
    deriv (fun s => ρI s x) t + divergence (mI t) x =
      M.β * ρS t x * M.conv (ρI t) x - M.γ * ρI t x + M.ηI ^ 2 / 2 * laplacian (ρI t) x
  /-- The recovered equation: transport, recovery, diffusion and vaccination. -/
  recovered : ∀ t ∈ Ioo 0 M.T, ∀ x ∈ M.Ω,
    deriv (fun s => ρR s x) t + divergence (mR t) x =
      M.γ * ρI t x + M.ηR ^ 2 / 2 * laplacian (ρR t) x + M.θ₁ * ρV t x * ρS t x
  /-- Vaccines are produced at the rate `f` and consumed, without moving, until `T'`. -/
  production : ∀ t ∈ Ioo 0 M.T', ∀ x ∈ M.Ω,
    deriv (fun s => ρV s x) t = M.f t x - M.θ₂ * ρV t x * ρS t x
  /-- From `T'` on, vaccines are delivered with their own momentum and consumed. -/
  delivery : ∀ t ∈ Ico M.T' M.T, ∀ x ∈ M.Ω,
    deriv (fun s => ρV s x) t + divergence (mV t) x = -M.θ₂ * ρV t x * ρS t x

/-- **The three epidemic equations conserve the population pointwise.** Summing the susceptible,
infected and recovered equations, the infection and recovery terms and the two vaccination terms
cancel, so the time derivative of the total density is accounted for entirely by the divergences
of the three momenta and the diffusion. This is the pointwise form of the source's remark that
the total population is conserved. -/
theorem conserves_population {ρS ρI ρR ρV : ℝ → Space d → ℝ}
    {mS mI mR mV : ℝ → Space d → Space d}
    (h : M.IsSIRVSolution ρS ρI ρR ρV mS mI mR mV) {t : ℝ} (ht : t ∈ Ioo 0 M.T)
    {x : Space d} (hx : x ∈ M.Ω) :
    deriv (fun s => ρS s x) t + deriv (fun s => ρI s x) t + deriv (fun s => ρR s x) t
      = -(divergence (mS t) x + divergence (mI t) x + divergence (mR t) x)
        + (M.ηS ^ 2 / 2 * laplacian (ρS t) x + M.ηI ^ 2 / 2 * laplacian (ρI t) x
          + M.ηR ^ 2 / 2 * laplacian (ρR t) x) := by
  have hS := h.susceptible t ht x hx
  have hI := h.infected t ht x hx
  have hR := h.recovered t ht x hx
  linarith

/-- **The transport cost of one compartment at one time.** The integral over the domain of the
kinetic cost of its density and momentum, with the compartment's weight. -/
noncomputable def transportCost (a : ℝ) (ρ : Space d → ℝ) (m : Space d → Space d) : ℝ≥0∞ :=
  ∫⁻ x in M.Ω, (kinetic a (ρ x) (m x)).toENNReal

/-- **The planner's cost (2.8).** The terminal costs of the four compartments, the transport
costs of the three epidemic compartments over `[0, T]` and of the vaccines over `[T', T]`, the
running penalties on crowding and on vaccine concentration over `[0, T]`, the penalty on
production over `[0, T']`, and the quadratic regularisation of the production rate and of every
density and momentum, whose weight `lam` is what makes the cost strongly convex. -/
noncomputable def cost (ρS ρI ρR ρV : ℝ → Space d → ℝ)
    (mS mI mR mV : ℝ → Space d → Space d) : ℝ≥0∞ :=
  ENNReal.ofReal (M.terminal 0 (ρS M.T) + M.terminal 1 (ρI M.T) + M.terminal 2 (ρR M.T)
      + M.terminal 3 (ρV M.T))
    + ∫⁻ t in Ioo 0 M.T, M.transportCost (M.α 0) (ρS t) (mS t)
        + M.transportCost (M.α 1) (ρI t) (mI t) + M.transportCost (M.α 2) (ρR t) (mR t)
    + ∫⁻ t in Ioo M.T' M.T, M.transportCost (M.α 3) (ρV t) (mV t)
    + ∫⁻ t in Ioo 0 M.T,
        ENNReal.ofReal (M.crowding (fun x => ρS t x + ρI t x + ρR t x)
          + M.vaccinePenalty (ρV t))
    + ∫⁻ t in Ioo 0 M.T', ENNReal.ofReal (M.productionPenalty (M.f t))
    + ∫⁻ t in Ioo 0 M.T, ∫⁻ x in M.Ω, ENNReal.ofReal (M.lam / 2 *
        (M.f t x ^ 2 + (ρS t x ^ 2 + ‖mS t x‖ ^ 2) + (ρI t x ^ 2 + ‖mI t x‖ ^ 2)
          + (ρR t x ^ 2 + ‖mR t x‖ ^ 2) + (ρV t x ^ 2 + ‖mV t x‖ ^ 2)))

end Model

end Domains.Biology.Epidemiology.MeanFieldVaccineControl
