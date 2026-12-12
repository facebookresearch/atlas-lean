/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.PDE.HeatKernel
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Parabolic–elliptic limit of the doubly parabolic Keller–Segel system

Biler and Brandolese compare, in the plane, the parabolic–elliptic Keller–Segel system

`uₜ = Δu - ∇·(u ∇φ)`, `Δφ + u = 0`

with the doubly parabolic system, for a relaxation time `τ > 0`,

`uₜ = Δu - ∇·(u ∇φ)`, `τ φₜ = Δφ + u`, `φ(0) = 0`,

both from the same datum `u₀`, in the scaling-invariant space of the decay norm
`‖u‖_𝒳 = ess sup_{t > 0, x} (t + ‖x‖²) |u(x, t)|` and the critical data space of
`‖u₀‖_E = ‖e^{tΔ} u₀‖_𝒳`.

Both systems are read in their Duhamel (mild) form `u = e^{tΔ}u₀ - B(u, u)`, where the
divergence is integrated by parts onto the heat kernel, so that the bilinear term asks nothing
of the derivatives of `u`: `bilinPE` is `B` for the parabolic–elliptic system, whose
chemoattractant gradient is the gradient `newtonGrad` of the logarithmic Newtonian potential,
and `bilinPP τ` is `B` for the doubly parabolic one, whose chemoattractant gradient
`chemGradPP τ` solves `τ φₜ = Δφ + u` from `φ(0) = 0`.

## Main statements

* `exists_unique_mild_of_normE_lt`: part 1 of the page, the global small solutions of both
  systems, with a bound on their decay norm, uniformly in `τ`.
* `tendsto_normX_mildPP_sub_mildPE`: part 2, the singular limit: the solutions of the doubly
  parabolic system converge in `𝒳` to the solution of the parabolic–elliptic system as
  `τ ↘ 0`.
* `tendsto_eLpNorm_mildPP_sub_mildPE`: part 3 for `𝓛 = L¹`: both solutions stay bounded in
  `L¹` uniformly in time, and the convergence holds uniformly in time in `L¹`.

Part 3 of the page also allows `𝓛` to be a shift-invariant Banach space of local measures, and
part 4 states that complex-valued solutions of the doubly parabolic system with a large
Schwartz datum blow up in every homogeneous Besov norm `Ḃ^{a,∞}_∞`. Neither spaces of local
measures nor homogeneous Besov spaces exist in the pinned Mathlib or in this repository, so
those two clauses are left to a later pull request that adds them; nothing here depends on
them.

Source: Piotr Biler and Lorenzo Brandolese, "On the parabolic-elliptic limit of the doubly
parabolic Keller-Segel system modelling chemotaxis", arXiv:0804.1000 (2008), Theorems 2.1, 3.1,
4.1 and 4.2, https://doi.org/10.48550/arXiv.0804.1000.
-/

@[expose] public section

namespace WantedExt.Biology.PatternFormation.KellerSegelParabolicEllipticLimitWanted

open Filter MeasureTheory Topology
open scoped ENNReal RealInnerProductSpace

/-- The plane `ℝ²`, as a Euclidean space, so that `‖·‖` is the Euclidean norm. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The heat semigroup `(e^{tΔ} f)(x) = ∫ Φ(t, x - y) f(y) dy`, with `Φ` the heat kernel.
Only `t > 0` is meaningful, and every statement below uses it there. -/
noncomputable def heatFlow (f : Plane → ℝ) (t : ℝ) (x : Plane) : ℝ :=
  ∫ y, MathlibExt.Analysis.PDE.HeatKernel.heatKernel Plane t (x - y) * f y

/-- The gradient `∇Φ(t, x) = -(x / (2t)) Φ(t, x)` of the heat kernel in its space variable. -/
noncomputable def heatKernelGrad (t : ℝ) (x : Plane) : Plane :=
  (-(MathlibExt.Analysis.PDE.HeatKernel.heatKernel Plane t x) / (2 * t)) • x

/-- The gradient `∇(-Δ)⁻¹v (x) = -(1 / 2π) ∫ (x - y) ‖x - y‖⁻² v(y) dy` of the logarithmic
Newtonian potential of `v`, the chemoattractant gradient of the parabolic–elliptic system. -/
noncomputable def newtonGrad (v : Plane → ℝ) (x : Plane) : Plane :=
  (-(1 / (2 * Real.pi))) • ∫ y, ((‖x - y‖ ^ 2)⁻¹ * v y) • (x - y)

/-- The chemoattractant gradient `∇φ^τ(·, s)` of the doubly parabolic system: the solution of
`τ φₜ = Δφ + v` from `φ(0) = 0` is `φ(s) = ∫₀ˢ e^{((s - σ)/τ)Δ} (v(σ)/τ) dσ`, so its gradient
is `∫₀ˢ τ⁻¹ ∫ ∇Φ((s - σ)/τ, y - z) v(z, σ) dz dσ`. -/
noncomputable def chemGradPP (τ : ℝ) (v : Plane → ℝ → ℝ) (y : Plane) (s : ℝ) : Plane :=
  ∫ σ in Set.Ioo 0 s, τ⁻¹ • ∫ z, (v z σ) • heatKernelGrad ((s - σ) / τ) (y - z)

/-- The Duhamel bilinear term of the parabolic–elliptic system,
`B₀(u, v)(t) = ∫₀ᵗ e^{(t-s)Δ} ∇·(u ∇(-Δ)⁻¹v)(s) ds`, with the divergence integrated by parts
onto the heat kernel. -/
noncomputable def bilinPE (u v : Plane → ℝ → ℝ) (x : Plane) (t : ℝ) : ℝ :=
  ∫ s in Set.Ioo 0 t,
    ∫ y, ⟪heatKernelGrad (t - s) (x - y), (u y s) • newtonGrad (fun z => v z s) y⟫

/-- The Duhamel bilinear term of the doubly parabolic system with relaxation time `τ`,
`B_τ(u, v)(t) = ∫₀ᵗ e^{(t-s)Δ} ∇·(u ∇φ^τ_v)(s) ds`, with the divergence integrated by parts
onto the heat kernel. -/
noncomputable def bilinPP (τ : ℝ) (u v : Plane → ℝ → ℝ) (x : Plane) (t : ℝ) : ℝ :=
  ∫ s in Set.Ioo 0 t, ∫ y, ⟪heatKernelGrad (t - s) (x - y), (u y s) • chemGradPP τ v y s⟫

/-- A mild solution of the parabolic–elliptic system with datum `u₀`:
`u(t) = e^{tΔ}u₀ - B₀(u, u)(t)` for every `t > 0`. -/
def IsMildPE (u₀ : Plane → ℝ) (u : Plane → ℝ → ℝ) : Prop :=
  ∀ x : Plane, ∀ t > 0, u x t = heatFlow u₀ t x - bilinPE u u x t

/-- A mild solution of the doubly parabolic system with relaxation time `τ` and datum `u₀`:
`u(t) = e^{tΔ}u₀ - B_τ(u, u)(t)` for every `t > 0`. -/
def IsMildPP (τ : ℝ) (u₀ : Plane → ℝ) (u : Plane → ℝ → ℝ) : Prop :=
  ∀ x : Plane, ∀ t > 0, u x t = heatFlow u₀ t x - bilinPP τ u u x t

/-- The reference measure of the decay norm: Lebesgue measure on the plane times Lebesgue
measure on the positive times. -/
noncomputable def spaceTime : Measure (Plane × ℝ) :=
  (volume : Measure Plane).prod (volume.restrict (Set.Ioi 0))

/-- The scaling-invariant decay norm `‖u‖_𝒳 = ess sup_{t > 0, x} (t + ‖x‖²) |u(x, t)|`, in
`ℝ≥0∞`, so that `u` lies in `𝒳` exactly when it is finite. -/
noncomputable def normX (u : Plane → ℝ → ℝ) : ℝ≥0∞ :=
  essSup (fun p : Plane × ℝ => ENNReal.ofReal ((p.2 + ‖p.1‖ ^ 2) * |u p.1 p.2|)) spaceTime

/-- The norm `‖u₀‖_E = ‖e^{tΔ}u₀‖_𝒳` of the critical data space `E`. -/
noncomputable def normE (u₀ : Plane → ℝ) : ℝ≥0∞ := normX fun x t => heatFlow u₀ t x

/-- **Global small solutions of both systems** (Biler and Brandolese, Theorems 2.1 and 3.1).
There are absolute constants `ε, β > 0` for the parabolic–elliptic system and `ε', β' > 0` for
the doubly parabolic system such that a datum `u₀` with `‖u₀‖_E < ε` (resp. `< ε'`) admits a
mild solution of that system (resp., for every `τ > 0`, of that system with relaxation time
`τ`) whose decay norm is at most `ε β` (resp. `ε' β'`), and only one such solution, two of them
agreeing in `𝒳`. The constants do not depend on `u₀`, and those of the doubly parabolic system
do not depend on `τ`.

Source: Biler and Brandolese (2008), Theorems 2.1 and 3.1. -/
theorem_wanted exists_unique_mild_of_normE_lt :
    ∃ ε β ε' β' : ℝ, 0 < ε ∧ 0 < β ∧ 0 < ε' ∧ 0 < β' ∧
      (∀ u₀ : Plane → ℝ, normE u₀ < ENNReal.ofReal ε →
        ∃ u : Plane → ℝ → ℝ, IsMildPE u₀ u ∧ normX u ≤ ENNReal.ofReal (ε * β) ∧
          ∀ v : Plane → ℝ → ℝ, IsMildPE u₀ v → normX v ≤ ENNReal.ofReal (ε * β) →
            normX (fun x t => v x t - u x t) = 0) ∧
      ∀ u₀ : Plane → ℝ, normE u₀ < ENNReal.ofReal ε' → ∀ τ > 0,
        ∃ u : Plane → ℝ → ℝ, IsMildPP τ u₀ u ∧ normX u ≤ ENNReal.ofReal (ε' * β') ∧
          ∀ v : Plane → ℝ → ℝ, IsMildPP τ u₀ v → normX v ≤ ENNReal.ofReal (ε' * β') →
            normX (fun x t => v x t - u x t) = 0

/-- **The singular limit `τ ↘ 0`** (Biler and Brandolese, Theorem 4.1). There is an absolute
constant `ε'' > 0` such that, for a datum `u₀` with `‖u₀‖_E < ε''`, a mild solution `u` of the
parabolic–elliptic system and mild solutions `u^τ` of the doubly parabolic system, all of decay
norm at most `M`, the difference `u^τ - u` tends to `0` in the decay norm as `τ ↘ 0`.

Source: Biler and Brandolese (2008), Theorem 4.1. -/
theorem_wanted tendsto_normX_mildPP_sub_mildPE :
    ∃ ε'' : ℝ, 0 < ε'' ∧ ∀ (M : ℝ) (u₀ : Plane → ℝ) (u : Plane → ℝ → ℝ)
      (uτ : ℝ → Plane → ℝ → ℝ), normE u₀ < ENNReal.ofReal ε'' →
      IsMildPE u₀ u → normX u ≤ ENNReal.ofReal M →
      (∀ τ > 0, IsMildPP τ u₀ (uτ τ) ∧ normX (uτ τ) ≤ ENNReal.ofReal M) →
      Tendsto (fun τ => normX fun x t => uτ τ x t - u x t) (𝓝[>] 0) (𝓝 0)

/-- **The singular limit in `L¹`** (Biler and Brandolese, Theorem 4.2, for `𝓛 = L¹`). There is
an absolute constant `ε₁ > 0` such that, for an integrable datum `u₀` which is nonnegative or
of small `L¹` norm and has `‖u₀‖_E < ε₁`, a mild solution `u` of the parabolic–elliptic system
and mild solutions `u^τ` of the doubly parabolic system, all of decay norm at most `M`, both
stay bounded in `L¹` uniformly in time, and `u^τ - u` tends to `0` in `L¹`, uniformly in time,
as `τ ↘ 0`.

Source: Biler and Brandolese (2008), Theorem 4.2, in the case `𝓛 = L¹`. -/
theorem_wanted tendsto_eLpNorm_mildPP_sub_mildPE :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ (M : ℝ) (u₀ : Plane → ℝ) (u : Plane → ℝ → ℝ)
      (uτ : ℝ → Plane → ℝ → ℝ), Integrable u₀ →
      ((∀ x, 0 ≤ u₀ x) ∨ eLpNorm u₀ 1 volume < ENNReal.ofReal ε₁) →
      normE u₀ < ENNReal.ofReal ε₁ →
      IsMildPE u₀ u → normX u ≤ ENNReal.ofReal M →
      (∀ τ > 0, IsMildPP τ u₀ (uτ τ) ∧ normX (uτ τ) ≤ ENNReal.ofReal M) →
      (∃ C : ℝ≥0∞, C < ⊤ ∧ (∀ t > 0, eLpNorm (fun x => u x t) 1 volume ≤ C) ∧
          ∀ τ > 0, ∀ t > 0, eLpNorm (fun x => uτ τ x t) 1 volume ≤ C) ∧
        Tendsto (fun τ => ⨆ t ∈ Set.Ioi (0 : ℝ),
          eLpNorm (fun x => uτ τ x t - u x t) 1 volume) (𝓝[>] 0) (𝓝 0)

end WantedExt.Biology.PatternFormation.KellerSegelParabolicEllipticLimitWanted
