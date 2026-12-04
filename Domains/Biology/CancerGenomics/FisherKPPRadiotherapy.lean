/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.Prod
public import MathlibExt.Analysis.PDE.PoissonDirichlet
public import MathlibExt.Geometry.Manifold.SmoothBoundary

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Fisher–KPP radiotherapy model

Chugunova, Ji, Taranets and Vasylyeva study the tumour cell density `u(x, t)` of a brain tumour,
normalized by the carrying capacity, on a bounded domain `Ω ⊂ ℝ^d` (`d ∈ {1, 2, 3}`) with smooth
boundary:

`u_t − ∇·(D(x) ∇u) = a(x, t) u (1 − u)` in `Ω_T = Ω × (0, T)`, `∇u · n = 0` on `∂Ω × (0, T)`,
`u(·, 0) = u₀`,

with heterogeneous diffusivity `D ∈ L^∞(Ω)`, `D ≥ d₀ > 0` (grey versus white matter) and net
growth rate `a(x, t) = ρ − R(x, t)`, where `ρ > 0` is the proliferation rate and `R ≥ 0` the
radiotherapy kill rate, given by the linear–quadratic survival model. The radiotherapy problem
minimizes the cumulative tumour burden `J(R) = ∫∫_{Ω_T} u_R` over the doses `R ∈ L^∞(Ω_T)` with
`0 ≤ R ≤ M` and total dose `∫∫_{Ω_T} R = Γ`.

This module defines the model, its weak formulation (Definition 3.1 of the source), the admissible
doses, the cost and the adjoint state, and proves the facts that need no parabolic theory: bounds
and monotonicity of the linear–quadratic kill rate, the nonemptiness criterion and convexity of
the admissible doses, the bounds on the growth rate and on the switching function `Φ u (u − 1)`,
non-vacuity of the weak formulation through spatially homogeneous solutions (the constants `0` and
`1` among them), and the threshold (bathtub) form of any dose that minimizes a bounded linear
functional over the admissible doses.

## Conventions

* Space–time functions are curried with time first: `u : ℝ → E d → ℝ`, `u t x = u(x, t)`; the
  cylinder `Ω_T` is the set `Ioo 0 T ×ˢ Ω` of `ℝ × ℝ^d`, with the product Lebesgue measure.
* Weak derivatives and test functions on `Ω` are those of
  `MathlibExt.Analysis.PDE.PoissonDirichlet` (`IsWeakPartialDerivOn`, `IsTestFunctionOn`).
* A weak solution is a representative that is continuous from `[0, T]` into `L²(Ω)`, as every
  weak solution of the source has one by the embedding (2.3); "for all `t ∈ [0, T]`" statements
  refer to it, and two weak solutions are the same when they agree in `L²(Ω)` at every time.
* `log 0 = 0` in Lean, so finiteness of `∫_Ω (|ln u₀| + |ln (1 − u₀)|)` is stated together with
  `0 < u₀ < 1` almost everywhere, which it implies for the extended logarithm.

## References

* M. Chugunova, H. Ji, R. Taranets, N. Vasylyeva, *Analysis of a radiotherapy model for brain
  tumors*, arXiv:2409.17903v1 (2024), <https://doi.org/10.48550/arXiv.2409.17903>; published in
  Studies in Applied Mathematics 155 (2025) e70074, <https://doi.org/10.1111/sapm.70074>. Numbers
  of equations, definitions and theorems are those of the arXiv version: Section 1 (the model and
  the linear–quadratic kill rate), Section 2 (function spaces), Definition 3.1 and assumption (3.2)
  (weak solutions), (3.3) (log-entropy condition), and Section 8: (8.1)–(8.3), (8.13), (8.14),
  Theorem 8.2, Proposition 8.2 and Theorem 8.3 (the bathtub principle).
-/

@[expose] public section

namespace Domains.Biology.CancerGenomics.FisherKPPRadiotherapy

open MeasureTheory Set Filter Topology Function
open scoped ENNReal NNReal Manifold
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn IsWeakPartialDerivOn)

variable {d : ℕ}

/-! ### The linear–quadratic radiotherapy kill rate -/

/-- **Linear–quadratic survival fraction.** For radiobiology parameters `μ, ν` and a radiation
dose `D` (in gray), the probability that a tumour cell survives the dose is
`S(μ, ν, D) = exp(−E)`, where `E = μ D + ν D²` is the linear–quadratic radiation effect. The
source fixes the ratio `μ / ν = 10` Gy, so that `ν = μ / 10` for doses in gray; the definition
keeps `μ` and `ν` separate and imposes no sign condition (the bounds below assume
`μ, ν, D ≥ 0`).

Source: M. Chugunova, H. Ji, R. Taranets, N. Vasylyeva, *Analysis of a radiotherapy model for
brain tumors*, arXiv:2409.17903v1 (2024), Section 1, `E = µ Dose + ν Dose²` and
`S = exp(−E)`. -/
noncomputable def survivalFraction (μ ν D : ℝ) : ℝ :=
  Real.exp (-(μ * D + ν * D ^ 2))

/-- **Radiotherapy kill rate.** For radiobiology parameters `μ, ν`, a set `therapy` of treatment
times and a dose distribution `Dose(x, t)` (`dose t x`), the loss term of the tumour model is the
probability of death during therapy and zero outside it:
`R(x, t) = 1 − S(μ, ν, Dose(x, t))` for `t ∈ therapy` and `R(x, t) = 0` for `t ∉ therapy`, where
`S` is `survivalFraction`.

Source: M. Chugunova, H. Ji, R. Taranets, N. Vasylyeva, *Analysis of a radiotherapy model for
brain tumors*, arXiv:2409.17903v1 (2024), Section 1, definition of `R(x, t)`. -/
noncomputable def radiotherapyKill (μ ν : ℝ) (therapy : Set ℝ) (dose : ℝ → E d → ℝ) (t : ℝ)
    (x : E d) : ℝ :=
  therapy.indicator (fun s => 1 - survivalFraction μ ν (dose s x)) t

/-- **Survival decreases strictly with the dose.** For `μ > 0` and `ν ≥ 0`, the survival fraction
`D ↦ exp(−(μ D + ν D²))` is strictly decreasing on `[0, ∞)`, equals `1` at `D = 0`, and lies in
`(0, 1]` for every `D ≥ 0`: the larger the dose, the smaller the probability of survival.

Source: M. Chugunova, H. Ji, R. Taranets, N. Vasylyeva, *Analysis of a radiotherapy model for
brain tumors*, arXiv:2409.17903v1 (2024), Section 1, remark after `S = exp(−E)`. -/
theorem survivalFraction_strictAntiOn {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 ≤ ν) :
    StrictAntiOn (survivalFraction μ ν) (Ici 0) ∧ survivalFraction μ ν 0 = 1 ∧
      ∀ D, 0 ≤ D → survivalFraction μ ν D ∈ Ioc 0 1 := by
  refine ⟨fun D₁ h₁ D₂ h₂ h12 => ?_, by simp [survivalFraction], fun D hD => ?_⟩
  · simp only [mem_Ici] at h₁ h₂
    unfold survivalFraction
    apply Real.exp_lt_exp.mpr
    nlinarith [mul_lt_mul_of_pos_left h12 hμ, mul_self_le_mul_self h₁ h12.le]
  · refine ⟨Real.exp_pos _, ?_⟩
    unfold survivalFraction
    rw [Real.exp_le_one_iff]
    nlinarith [mul_nonneg hμ.le hD, mul_nonneg hν (sq_nonneg D)]

/-- **Bounds on the radiotherapy kill rate.** For `μ, ν ≥ 0` and a dose with
`0 ≤ Dose(x, t) ≤ D_max`, the kill rate satisfies `0 ≤ R(x, t) ≤ 1 − S(μ, ν, D_max)`, and
`1 − S(μ, ν, D_max) < 1`: a bounded dose kills at a bounded rate below one, so a measurable kill
rate with total `Γ` is an admissible dose (`IsAdmissibleDose`) with cap `M = 1 − S(μ, ν, D_max)`.

Source: M. Chugunova, H. Ji, R. Taranets, N. Vasylyeva, *Analysis of a radiotherapy model for
brain tumors*, arXiv:2409.17903v1 (2024), Section 1, definition of `R(x, t)`, and (8.2). -/
theorem radiotherapyKill_mem_Icc {μ ν Dmax : ℝ} (hμ : 0 ≤ μ) (hν : 0 ≤ ν) {therapy : Set ℝ}
    {dose : ℝ → E d → ℝ} {t : ℝ} {x : E d} (h0 : 0 ≤ dose t x) (hle : dose t x ≤ Dmax) :
    radiotherapyKill μ ν therapy dose t x ∈ Icc 0 (1 - survivalFraction μ ν Dmax) ∧
      1 - survivalFraction μ ν Dmax < 1 := by
  have hS : survivalFraction μ ν Dmax ≤ survivalFraction μ ν (dose t x) := by
    unfold survivalFraction
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hle hμ, mul_self_le_mul_self h0 hle]
  have hS1 : survivalFraction μ ν (dose t x) ≤ 1 := by
    unfold survivalFraction
    rw [Real.exp_le_one_iff]
    nlinarith [mul_nonneg hμ h0, mul_nonneg hν (sq_nonneg (dose t x))]
  have hpos : 0 < survivalFraction μ ν Dmax := Real.exp_pos _
  refine ⟨?_, by linarith⟩
  unfold radiotherapyKill
  by_cases ht : t ∈ therapy
  · rw [indicator_of_mem ht]
    exact ⟨by linarith, by linarith⟩
  · rw [indicator_of_notMem ht]
    exact ⟨le_rfl, by linarith⟩

/-! ### Domain, diffusivity and weak solutions -/

/-- **Bounded domain with smooth boundary.** A set `Ω ⊆ ℝ^d` is a bounded domain with smooth
boundary when it is bounded, connected (in particular nonempty), and has smooth boundary in the
sense of `Manifold.HasSmoothBoundary` for `ℝ^d` modelled on itself: `Ω` is open, and near each
point `p ∈ ∂Ω` it is the strict sublevel set `{ρ < 0}` of a `C^∞` function `ρ` with `ρ p = 0` and
`Dρ(p) ≠ 0`.

Source: M. Chugunova, H. Ji, R. Taranets, N. Vasylyeva, *Analysis of a radiotherapy model for
brain tumors*, arXiv:2409.17903v1 (2024), Section 1, "a bounded domain with a smooth boundary
`∂Ω`". -/
structure IsSmoothBoundedDomain (Ω : Set (E d)) : Prop where
  /-- `Ω` is bounded. -/
  isBounded : Bornology.IsBounded Ω
  /-- `Ω` is connected, hence nonempty. -/
  isConnected : IsConnected Ω
  /-- `Ω` is open with smooth boundary. -/
  hasSmoothBoundary : Manifold.HasSmoothBoundary 𝓘(ℝ, E d) Ω

/-- **Admissible diffusivity (3.2).** A diffusivity `D : ℝ^d → ℝ` satisfies the source's
assumption (3.2) on `Ω` with constant `d₀` when `d₀ > 0`, `D ∈ L^∞(Ω)` and `D ≥ d₀` almost
everywhere on `Ω`. A grey/white matter diffusivity, `D = D_g` on grey and `D = D_w` on white
tissue with `D_w, D_g > 0`, is an example with `d₀ = min D_g D_w`.

Source: M. Chugunova, H. Ji, R. Taranets, N. Vasylyeva, *Analysis of a radiotherapy model for
brain tumors*, arXiv:2409.17903v1 (2024), Section 1 and assumption (3.2). -/
structure IsAdmissibleDiffusivity (Ω : Set (E d)) (D : E d → ℝ) (d₀ : ℝ) : Prop where
  /-- The lower bound is positive. -/
  pos : 0 < d₀
  /-- `D ∈ L^∞(Ω)`. -/
  memLp_top : MemLp D ∞ (volume.restrict Ω)
  /-- `D ≥ d₀` almost everywhere on `Ω`. -/
  le_ae : ∀ᵐ x ∂(volume.restrict Ω), d₀ ≤ D x

/-- **Space–time test function on `(0, T)`.** A function `φ(x, t)` (`φ t x`) is a test function on
`(0, T)` when `(t, x) ↦ φ t x` is `C^∞` on `ℝ × ℝ^d`, has compact support, and its support lies in
`(0, T) × ℝ^d`. Its restrictions to `Ω_T` are the smooth functions on `Ω̄ × [0, T]` that vanish
near `t = 0` and `t = T`; they need not vanish on `∂Ω`, which is how a weak formulation encodes
the Neumann condition `∇u · n = 0`.

Source: M. Chugunova, H. Ji, R. Taranets, N. Vasylyeva, *Analysis of a radiotherapy model for
brain tumors*, arXiv:2409.17903v1 (2024), Definition 3.1, test functions
`ϕ ∈ L²(0, T; H¹(Ω))`, of which these form a dense subset. -/
def IsSpaceTimeTestFunction (T : ℝ) (φ : ℝ → E d → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) (uncurry φ) ∧ HasCompactSupport (uncurry φ) ∧
    tsupport (uncurry φ) ⊆ Ioo 0 T ×ˢ univ

/-- **Weak spatial gradient in `L²(0, T; H¹(Ω))`.** A space–time function `u(x, t)` (`u t x`)
belongs to `L²(0, T; H¹(Ω))` with weak spatial gradient `Du = (Du₁, …, Du_d)` (`Du i t x`) when
`u` and every `Duᵢ` lie in `L²(Ω_T)` and, for almost every `t ∈ (0, T)`, each `Duᵢ(·, t)` is the
weak partial derivative `∂ᵢ u(·, t)` on `Ω` (`IsWeakPartialDerivOn`).

Source: M. Chugunova, H. Ji, R. Taranets, N. Vasylyeva, *Analysis of a radiotherapy model for
brain tumors*, arXiv:2409.17903v1 (2024), Section 2, the spaces `L^p(0, T; X)` and
`H¹(Ω) = W^{1,2}(Ω)`. -/
structure IsSpatialWeakGradient (Ω : Set (E d)) (T : ℝ) (u : ℝ → E d → ℝ)
    (Du : Fin d → ℝ → E d → ℝ) : Prop where
  /-- `u ∈ L²(Ω_T)`. -/
  memLp : MemLp (uncurry u) 2 (volume.restrict (Ioo 0 T ×ˢ Ω))
  /-- Each `Duᵢ ∈ L²(Ω_T)`. -/
  grad_memLp : ∀ i, MemLp (uncurry (Du i)) 2 (volume.restrict (Ioo 0 T ×ˢ Ω))
  /-- For almost every `t`, `Duᵢ(·, t)` is the weak derivative `∂ᵢ u(·, t)` on `Ω`. -/
  isWeakPartialDerivOn : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ i,
    IsWeakPartialDerivOn Ω i (u t) (Du i t)

/-- **Weak solution of a reaction–diffusion equation with Neumann condition.** For a diffusivity
`D`, a reaction term `F(x, t, w)` (`F t x w`), initial data `u₀` and `T > 0`, a function `u`
(`u t x`) with weak spatial gradient `Du` is a weak solution of
`u_t − ∇·(D ∇u) = F(x, t, u)` in `Ω_T`, `∇u · n = 0` on `∂Ω × (0, T)`, `u(·, 0) = u₀`, when

1. `u ∈ V²(Ω_T) = L^∞(0, T; L²(Ω)) ∩ L²(0, T; H¹(Ω))`, with weak spatial gradient `Du`;
2. `∂_t u ∈ L²(0, T; (H¹(Ω))*)`: some `C` bounds `|∫∫_{Ω_T} u ∂_t φ|` by
   `C (∫∫_{Ω_T} (φ² + |∇φ|²))^{1/2}` for every test function `φ` on `(0, T)`;
3. `t ↦ u(·, t)` is continuous from `[0, T]` into `L²(Ω)` (the embedding (2.3)), and
   `u(·, 0) = u₀` almost everywhere on `Ω`: the initial condition holds in `L²(Ω)`;
4. `F(x, t, u)` is integrable on `Ω_T` (automatic for the Fisher–KPP term with bounded growth rate,
   since `u ∈ L²(Ω_T)`; stated so that no integral below takes Lean's junk value);
5. for every test function `φ` on `(0, T)`,
   `∫∫_{Ω_T} (−u ∂_t φ + D ∇u · ∇φ) = ∫∫_{Ω_T} F(x, t, u) φ`.

Since test functions vanish near `t = 0` and `t = T`, (2) identifies `∂_t u` and (5) is the
identity (3.1) `∫_0^T ⟨∂_t u, ϕ⟩ + ∫∫ D ∇u ∇ϕ = ∫∫ F ϕ` on a dense set of `ϕ ∈ L²(0, T; H¹(Ω))`;
test functions are not required to vanish on `∂Ω`, which encodes the Neumann condition. The
integrals of (5) are finite when `D ∈ L^∞(Ω)` (assumption (3.2)), which the results using this
notion assume.

Source: M. Chugunova, H. Ji, R. Taranets, N. Vasylyeva, *Analysis of a radiotherapy model for
brain tumors*, arXiv:2409.17903v1 (2024), Definition 3.1 and the embedding (2.3). -/
structure IsNeumannWeakSolutionWith (Ω : Set (E d)) (D : E d → ℝ) (F : ℝ → E d → ℝ → ℝ)
    (u₀ : E d → ℝ) (T : ℝ) (u : ℝ → E d → ℝ) (Du : Fin d → ℝ → E d → ℝ) : Prop where
  /-- `u ∈ L²(0, T; H¹(Ω))` with weak spatial gradient `Du`. -/
  spatialWeakGradient : IsSpatialWeakGradient Ω T u Du
  /-- `u ∈ L^∞(0, T; L²(Ω))`. -/
  essBdd : ∃ C : ℝ≥0∞, C ≠ ∞ ∧
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), eLpNorm (u t) 2 (volume.restrict Ω) ≤ C
  /-- `∂_t u ∈ L²(0, T; (H¹(Ω))*)`. -/
  timeDeriv_bound : ∃ C : ℝ, ∀ φ, IsSpaceTimeTestFunction T φ →
    |∫ p in Ioo 0 T ×ˢ Ω, u p.1 p.2 * deriv (fun s => φ s p.2) p.1| ≤
      C * √(∫ p in Ioo 0 T ×ˢ Ω, (φ p.1 p.2 ^ 2 + ∑ i, partialDeriv i (φ p.1) p.2 ^ 2))
  /-- Every time slice `u(·, t)`, `t ∈ [0, T]`, lies in `L²(Ω)`. -/
  memLp_slice : ∀ t ∈ Icc 0 T, MemLp (u t) 2 (volume.restrict Ω)
  /-- `t ↦ u(·, t)` is continuous from `[0, T]` into `L²(Ω)`. -/
  continuous_slice : ∀ s ∈ Icc 0 T,
    Tendsto (fun t => eLpNorm (u t - u s) 2 (volume.restrict Ω)) (𝓝[Icc 0 T] s) (𝓝 0)
  /-- The initial condition `u(·, 0) = u₀` in `L²(Ω)`. -/
  initial : u 0 =ᵐ[volume.restrict Ω] u₀
  /-- The reaction term `F(x, t, u)` is integrable on `Ω_T`. -/
  reaction_integrable : IntegrableOn (fun p : ℝ × E d => F p.1 p.2 (u p.1 p.2)) (Ioo 0 T ×ˢ Ω)
  /-- The weak form of the equation with the Neumann condition. -/
  weak_eq : ∀ φ, IsSpaceTimeTestFunction T φ →
    ∫ p in Ioo 0 T ×ˢ Ω, (-u p.1 p.2 * deriv (fun s => φ s p.2) p.1 +
        D p.2 * ∑ i, Du i p.1 p.2 * partialDeriv i (φ p.1) p.2) =
      ∫ p in Ioo 0 T ×ˢ Ω, F p.1 p.2 (u p.1 p.2) * φ p.1 p.2

/-- **Weak solution with Neumann condition.** `u` is a weak solution of
`u_t − ∇·(D ∇u) = F(x, t, u)` in `Ω_T`, `∇u · n = 0`, `u(·, 0) = u₀`, when it is one, in the sense
of `IsNeumannWeakSolutionWith`, for some weak spatial gradient `Du`.

Source: M. Chugunova, H. Ji, R. Taranets, N. Vasylyeva, *Analysis of a radiotherapy model for
brain tumors*, arXiv:2409.17903v1 (2024), Definition 3.1. -/
def IsNeumannWeakSolution (Ω : Set (E d)) (D : E d → ℝ) (F : ℝ → E d → ℝ → ℝ) (u₀ : E d → ℝ)
    (T : ℝ) (u : ℝ → E d → ℝ) : Prop :=
  ∃ Du, IsNeumannWeakSolutionWith Ω D F u₀ T u Du

/-- **Weak solution of the Fisher–KPP tumour model.** `u` is a weak solution on `(0, T)` of
`u_t − ∇·(D(x) ∇u) = a(x, t) u (1 − u)` in `Ω_T`, `∇u · n = 0` on `∂Ω × (0, T)`, `u(·, 0) = u₀`
(the source's (1.1)–(1.3)), for a net growth rate `a(x, t)` (`a t x`); in the radiotherapy model
`a = ρ − R` with proliferation rate `ρ` and kill rate `R`.

Source: M. Chugunova, H. Ji, R. Taranets, N. Vasylyeva, *Analysis of a radiotherapy model for
brain tumors*, arXiv:2409.17903v1 (2024), (1.1)–(1.3) and Definition 3.1. -/
def IsFisherKPPWeakSolution (Ω : Set (E d)) (D : E d → ℝ) (a : ℝ → E d → ℝ) (u₀ : E d → ℝ)
    (T : ℝ) (u : ℝ → E d → ℝ) : Prop :=
  IsNeumannWeakSolution Ω D (fun t x w => a t x * w * (1 - w)) u₀ T u

/-- **Finite log-entropy (3.3).** A function `v` on `Ω` satisfies the source's condition (3.3),
`0 ≤ v ≤ 1` and `∫_Ω (|ln v| + |ln (1 − v)|) dx < ∞`, written here as `0 < v < 1` almost
everywhere on `Ω` together with integrability of `|ln v| + |ln (1 − v)|` on `Ω`. With the extended
logarithm (`ln 0 = −∞`) the finite integral forces `v ≠ 0` and `v ≠ 1` almost everywhere, so the
two forms agree; the strict bounds are written out because Lean's `Real.log 0 = 0`.

Source: M. Chugunova, H. Ji, R. Taranets, N. Vasylyeva, *Analysis of a radiotherapy model for
brain tumors*, arXiv:2409.17903v1 (2024), (3.3) and (3.4). -/
def LogEntropyFinite (Ω : Set (E d)) (v : E d → ℝ) : Prop :=
  (∀ᵐ x ∂(volume.restrict Ω), 0 < v x ∧ v x < 1) ∧
    IntegrableOn (fun x => |Real.log (v x)| + |Real.log (1 - v x)|) Ω

/-! ### Admissible doses, cost and adjoint state -/

/-- **Admissible radiotherapy doses (8.2).** For a dose cap `M` and a total dose `Γ`, a kill rate
`R(x, t)` (`R t x`) is admissible on `Ω_T` when `R ∈ L^∞(Ω_T)`, `0 ≤ R ≤ M` almost everywhere on
`Ω_T`, and `∫∫_{Ω_T} R dx dt = Γ`.

Source: M. Chugunova, H. Ji, R. Taranets, N. Vasylyeva, *Analysis of a radiotherapy model for
brain tumors*, arXiv:2409.17903v1 (2024), (8.2). -/
def IsAdmissibleDose (Ω : Set (E d)) (T M Γ : ℝ) (R : ℝ → E d → ℝ) : Prop :=
  MemLp (uncurry R) ∞ (volume.restrict (Ioo 0 T ×ˢ Ω)) ∧
    (∀ᵐ p ∂(volume.restrict (Ioo 0 T ×ˢ Ω)), 0 ≤ R p.1 p.2 ∧ R p.1 p.2 ≤ M) ∧
    ∫ p in Ioo 0 T ×ˢ Ω, R p.1 p.2 = Γ

/-- **Cumulative tumour burden (8.1).** The cost of a tumour density `u(x, t)` (`u t x`) over the
treatment period is `J = ∫_0^T ∫_Ω u(x, t) dx dt`; the radiotherapy problem minimizes it over the
states of the admissible doses.

Source: M. Chugunova, H. Ji, R. Taranets, N. Vasylyeva, *Analysis of a radiotherapy model for
brain tumors*, arXiv:2409.17903v1 (2024), (8.1). -/
noncomputable def tumourBurden (Ω : Set (E d)) (T : ℝ) (u : ℝ → E d → ℝ) : ℝ :=
  ∫ p in Ioo 0 T ×ˢ Ω, u p.1 p.2

/-- **Optimal radiotherapy dose (8.4).** A dose `R*` with state `u*` is optimal when `R*` is
admissible (`IsAdmissibleDose`), `u*` is a weak solution of the Fisher–KPP model with growth rate
`ρ − R*`, and `J(u*) ≤ J(u)` for every admissible dose `R` and every weak solution `u` of the
model with growth rate `ρ − R`, where `J` is the tumour burden `tumourBurden`.

Source: M. Chugunova, H. Ji, R. Taranets, N. Vasylyeva, *Analysis of a radiotherapy model for
brain tumors*, arXiv:2409.17903v1 (2024), (8.1), (8.2) and (8.4). -/
def IsOptimalDose (Ω : Set (E d)) (D : E d → ℝ) (ρ : ℝ) (u₀ : E d → ℝ) (T M Γ : ℝ)
    (R u : ℝ → E d → ℝ) : Prop :=
  IsAdmissibleDose Ω T M Γ R ∧ IsFisherKPPWeakSolution Ω D (fun t x => ρ - R t x) u₀ T u ∧
    ∀ R' u', IsAdmissibleDose Ω T M Γ R' →
      IsFisherKPPWeakSolution Ω D (fun t x => ρ - R' t x) u₀ T u' →
        tumourBurden Ω T u ≤ tumourBurden Ω T u'

/-- **Adjoint state (8.13).** For a dose `R*` and state `u*`, `Φ(x, t)` (`Φ t x`) is a weak
solution of the backward adjoint problem
`Φ_t + ∇·(D ∇Φ) + (ρ − R*)(1 − 2u*) Φ = −1` in `Ω_T`, `∇Φ · n = 0`, `Φ(·, T) = 0`,
when its time reversal `Θ(x, t) = Φ(x, T − t)` is a weak solution (`IsNeumannWeakSolution`) of the
forward problem (8.14): `Θ_t − ∇·(D ∇Θ) − b Θ = 1`, `∇Θ · n = 0`, `Θ(·, 0) = 0`, with
`b(x, t) = (ρ − R*(x, T − t))(1 − 2u*(x, T − t))`.

Source: M. Chugunova, H. Ji, R. Taranets, N. Vasylyeva, *Analysis of a radiotherapy model for
brain tumors*, arXiv:2409.17903v1 (2024), (8.13) and (8.14). -/
def IsAdjointState (Ω : Set (E d)) (D : E d → ℝ) (ρ : ℝ) (R u : ℝ → E d → ℝ) (T : ℝ)
    (Φ : ℝ → E d → ℝ) : Prop :=
  IsNeumannWeakSolution Ω D
    (fun t x w => (ρ - R (T - t) x) * (1 - 2 * u (T - t) x) * w + 1) (fun _ => 0) T
    (fun t x => Φ (T - t) x)

/-- **Switching function.** For an adjoint state `Φ` and a state `u`, the switching function of
the radiotherapy problem is `g(x, t) = Φ(x, t) u(x, t) (u(x, t) − 1)`; the necessary optimality
condition says that an optimal dose minimizes `R ↦ ∫∫_{Ω_T} R g` over the admissible doses.

Source: M. Chugunova, H. Ji, R. Taranets, N. Vasylyeva, *Analysis of a radiotherapy model for
brain tumors*, arXiv:2409.17903v1 (2024), Theorem 8.2. -/
def switchingFunction (Φ u : ℝ → E d → ℝ) (t : ℝ) (x : E d) : ℝ :=
  Φ t x * u t x * (u t x - 1)

/-! ### Helper lemmas -/

private lemma IsSpaceTimeTestFunction.differentiable {T : ℝ} {φ : ℝ → E d → ℝ}
    (hφ : IsSpaceTimeTestFunction T φ) : Differentiable ℝ (uncurry φ) :=
  hφ.1.differentiable (by simp)

private lemma IsSpaceTimeTestFunction.continuous_fderiv_apply {T : ℝ} {φ : ℝ → E d → ℝ}
    (hφ : IsSpaceTimeTestFunction T φ) (v : ℝ × E d) :
    Continuous fun p : ℝ × E d => fderiv ℝ (uncurry φ) p v :=
  (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const

private lemma IsSpaceTimeTestFunction.hasCompactSupport_fderiv_apply {T : ℝ} {φ : ℝ → E d → ℝ}
    (hφ : IsSpaceTimeTestFunction T φ) (v : ℝ × E d) :
    HasCompactSupport fun p : ℝ × E d => fderiv ℝ (uncurry φ) p v :=
  (hφ.2.1.fderiv (𝕜 := ℝ)).comp_left (g := fun L : ℝ × E d →L[ℝ] ℝ => L v) (by simp)

private lemma IsSpaceTimeTestFunction.apply_eq_zero {T : ℝ} {φ : ℝ → E d → ℝ}
    (hφ : IsSpaceTimeTestFunction T φ) {t : ℝ} (ht : t ∉ Ioo 0 T) (x : E d) : φ t x = 0 := by
  have : (t, x) ∉ tsupport (uncurry φ) := fun h => ht (hφ.2.2 h).1
  exact image_eq_zero_of_notMem_tsupport (f := uncurry φ) this

private lemma hasDerivAt_slice {φ : ℝ → E d → ℝ} (hφ : Differentiable ℝ (uncurry φ)) (t : ℝ)
    (x : E d) : HasDerivAt (fun s => φ s x) (fderiv ℝ (uncurry φ) (t, x) (1, 0)) t := by
  have h1 : HasDerivAt (fun s : ℝ => (s, x)) ((1 : ℝ), (0 : E d)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  exact (hφ (t, x)).hasFDerivAt.comp_hasDerivAt t h1

private lemma partialDeriv_slice_eq {φ : ℝ → E d → ℝ} (hφ : Differentiable ℝ (uncurry φ))
    (i : Fin d) (t : ℝ) (x : E d) :
    partialDeriv i (φ t) x = fderiv ℝ (uncurry φ) (t, x) (0, EuclideanSpace.single i 1) := by
  have h1 : HasFDerivAt (fun y : E d => (t, y)) (ContinuousLinearMap.inr ℝ ℝ (E d)) x :=
    hasFDerivAt_prodMk_right t x
  have h : HasFDerivAt (φ t)
      ((fderiv ℝ (uncurry φ) (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ (E d))) x :=
    (hφ (t, x)).hasFDerivAt.comp x h1
  simp [partialDeriv, h.fderiv]

/-- Integrability on any set of `f(t) ψ(t, x)` for continuous `f` and continuous compactly
supported `ψ`. -/
private lemma integrableOn_mul_of_hasCompactSupport {f : ℝ → ℝ} (hf : Continuous f)
    {ψ : ℝ × E d → ℝ} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) (S : Set (ℝ × E d)) :
    IntegrableOn (fun p => f p.1 * ψ p) S :=
  (((hf.comp continuous_fst).mul hψ).integrable_of_hasCompactSupport
    (hψc.mul_left (f := fun p : ℝ × E d => f p.1))).integrableOn

private lemma integral_cylinder {Ω : Set (E d)} {T : ℝ} {G : ℝ × E d → ℝ}
    (hG : IntegrableOn G (Ioo 0 T ×ˢ Ω)) :
    ∫ p in Ioo 0 T ×ˢ Ω, G p = ∫ x in Ω, ∫ t in Ioo 0 T, G (t, x) := by
  have hG' : Integrable G ((volume.restrict (Ioo 0 T)).prod (volume.restrict Ω)) := by
    rw [Measure.prod_restrict]
    exact hG
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact integral_prod_symm G hG'

private lemma integral_Ioo_mul_timeDeriv {f f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t)
    (hf' : Continuous f') {T : ℝ} (hT : 0 < T) {φ : ℝ → E d → ℝ}
    (hφ : IsSpaceTimeTestFunction T φ) (x : E d) :
    ∫ t in Ioo 0 T, f t * fderiv ℝ (uncurry φ) (t, x) (1, 0) = -∫ t in Ioo 0 T, f' t * φ t x := by
  have hc : Continuous fun t : ℝ => fderiv ℝ (uncurry φ) (t, x) (1, 0) :=
    (hφ.continuous_fderiv_apply (1, 0)).comp (continuous_id.prodMk continuous_const)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := T) (u := f)
    (v := fun s => φ s x) (fun t _ => hf t) (fun t _ => hasDerivAt_slice hφ.differentiable t x)
    (hf'.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
  rw [hφ.apply_eq_zero (by simp) x, hφ.apply_eq_zero (by simp) x] at hibp
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hT.le, ← intervalIntegral.integral_of_le hT.le, hibp]
  ring

private lemma integral_cylinder_mul_timeDeriv {Ω : Set (E d)} {f f' : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : Continuous f') {T : ℝ} (hT : 0 < T)
    {φ : ℝ → E d → ℝ} (hφ : IsSpaceTimeTestFunction T φ) :
    ∫ p in Ioo 0 T ×ˢ Ω, f p.1 * deriv (fun s => φ s p.2) p.1 =
      -∫ p in Ioo 0 T ×ˢ Ω, f' p.1 * φ p.1 p.2 := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun t => (hf t).continuousAt
  have h1 : IntegrableOn (fun p : ℝ × E d => f p.1 * fderiv ℝ (uncurry φ) p (1, 0))
      (Ioo 0 T ×ˢ Ω) :=
    integrableOn_mul_of_hasCompactSupport hfc (hφ.continuous_fderiv_apply (1, 0))
      (hφ.hasCompactSupport_fderiv_apply (1, 0)) _
  have h2 : IntegrableOn (fun p : ℝ × E d => f' p.1 * φ p.1 p.2) (Ioo 0 T ×ˢ Ω) :=
    integrableOn_mul_of_hasCompactSupport hf' (ψ := uncurry φ) hφ.1.continuous hφ.2.1 _
  calc ∫ p in Ioo 0 T ×ˢ Ω, f p.1 * deriv (fun s => φ s p.2) p.1
      = ∫ p in Ioo 0 T ×ˢ Ω, f p.1 * fderiv ℝ (uncurry φ) p (1, 0) := by
        congr 1
        funext p
        rw [(hasDerivAt_slice hφ.differentiable p.1 p.2).deriv]
    _ = ∫ x in Ω, ∫ t in Ioo 0 T, f t * fderiv ℝ (uncurry φ) (t, x) (1, 0) :=
        integral_cylinder h1
    _ = ∫ x in Ω, -∫ t in Ioo 0 T, f' t * φ t x := by
        congr 1
        funext x
        exact integral_Ioo_mul_timeDeriv hf hf' hT hφ x
    _ = -∫ p in Ioo 0 T ×ˢ Ω, f' p.1 * φ p.1 p.2 := by
        rw [integral_neg, integral_cylinder h2]

private lemma integral_partialDeriv_eq_zero {Ω : Set (E d)} {φ : E d → ℝ}
    (hφ : IsTestFunctionOn Ω φ) (i : Fin d) : ∫ x in Ω, partialDeriv i φ x = 0 := by
  have hdiff : Differentiable ℝ φ := hφ.1.differentiable (by simp)
  have hcont : Continuous fun x => partialDeriv i φ x :=
    (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcs : HasCompactSupport fun x => partialDeriv i φ x :=
    (hφ.2.1.fderiv (𝕜 := ℝ)).comp_left
      (g := fun L : E d →L[ℝ] ℝ => L (EuclideanSpace.single i (1 : ℝ))) (by simp)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := fun _ : E d => (1 : ℝ)) (g := φ) (v := EuclideanSpace.single i (1 : ℝ))
      (by simp) (by simpa [partialDeriv] using hcont.integrable_of_hasCompactSupport hcs)
      (by simpa using hφ.1.continuous.integrable_of_hasCompactSupport hφ.2.1)
      (fun _ _ => differentiableAt_const _) (fun x _ => hdiff x)
    simpa [partialDeriv] using h
  · intro x hx
    have hxs : x ∉ tsupport φ := fun h => hx (hφ.2.2 h)
    have : fderiv ℝ φ x = 0 := by
      by_contra h
      exact hxs (support_fderiv_subset ℝ (mem_support.2 h))
    simp [partialDeriv, this]

private lemma isWeakPartialDerivOn_const {Ω : Set (E d)} (i : Fin d) (c : ℝ) :
    IsWeakPartialDerivOn Ω i (fun _ => c) (fun _ => 0) := by
  intro φ hφ
  simp [integral_const_mul, integral_partialDeriv_eq_zero hφ i]

private lemma isFiniteMeasure_cylinder {Ω : Set (E d)} (hΩ : volume Ω ≠ ∞) (T : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioo 0 T ×ˢ Ω)) := by
  refine isFiniteMeasure_restrict.2 ?_
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_ne_top (by simp) hΩ

private lemma measureReal_cylinder {Ω : Set (E d)} {T : ℝ} (hT : 0 ≤ T) :
    (volume.restrict (Ioo 0 T ×ˢ Ω)).real univ = T * volume.real Ω := by
  rw [measureReal_def, Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Ioo, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith), sub_zero]
  rfl

private lemma integral_abs_le_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {ψ : α → ℝ} (hψ : MemLp ψ 2 μ) :
    ∫ a, |ψ a| ∂μ ≤ √(μ.real univ) * √(∫ a, ψ a ^ 2 ∂μ) := by
  have hψ' : MemLp (fun a => |ψ a|) (ENNReal.ofReal 2) μ := by
    rw [ENNReal.ofReal_ofNat]
    exact hψ.abs
  have h1 : MemLp (fun _ : α => (1 : ℝ)) (ENNReal.ofReal 2) μ := memLp_const 1
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (ae_of_all _ fun a => abs_nonneg (ψ a)) (ae_of_all _ fun _ => zero_le_one) hψ' h1
  simp only [mul_one, Real.one_rpow, integral_const, smul_eq_mul] at h
  have hsq : ∀ a, |ψ a| ^ (2 : ℝ) = ψ a ^ 2 := fun a => by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
  simp only [hsq] at h
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, mul_comm]
  simpa using h

private lemma integrable_of_ae_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {h : α → ℝ} (hm : AEStronglyMeasurable h μ) {C : ℝ}
    (hC : ∀ᵐ x ∂μ, |h x| ≤ C) : Integrable h μ :=
  (memLp_top_of_bound hm C (hC.mono fun x hx => by rwa [Real.norm_eq_abs])).integrable le_top

/-! ### Non-vacuity: spatially homogeneous weak solutions -/

/-- **Spatially homogeneous weak solutions.** Let `Ω` be measurable with finite measure, `T > 0`,
and `f : ℝ → ℝ` differentiable with continuous derivative `f'`. If `F(x, t, f(t)) = f'(t)` for
all `t ∈ (0, T)` and `x ∈ Ω`, and `u₀ = f(0)` on `Ω`, then `u(x, t) = f(t)` is a weak solution, in
the sense of `IsNeumannWeakSolution` (with weak gradient `0`), of
`u_t − ∇·(D ∇u) = F(x, t, u)`, `∇u · n = 0`, `u(·, 0) = u₀`, for every diffusivity `D`: a solution
of the ordinary differential equation `f' = F(·, ·, f)` solves the Neumann problem. This covers
the constant solutions `0` and `1` of the Fisher–KPP model and its logistic solutions for a
constant growth rate.

Source: M. Chugunova, H. Ji, R. Taranets, N. Vasylyeva, *Analysis of a radiotherapy model for
brain tumors*, arXiv:2409.17903v1 (2024), Definition 3.1. -/
theorem isNeumannWeakSolution_of_spaceHomogeneous {Ω : Set (E d)} (hΩm : MeasurableSet Ω)
    (hΩ : volume Ω ≠ ∞) {D : E d → ℝ} {F : ℝ → E d → ℝ → ℝ} {u₀ : E d → ℝ} {T : ℝ} (hT : 0 < T)
    {f f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : Continuous f')
    (hF : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, F t x (f t) = f' t) (hu₀ : ∀ x ∈ Ω, u₀ x = f 0) :
    IsNeumannWeakSolution Ω D F u₀ T (fun t _ => f t) := by
  have := isFiniteMeasure_cylinder hΩ T
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.2 hΩ
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun t => (hf t).continuousAt
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (hfc.continuousOn (s := Icc 0 T))
  obtain ⟨K', hK'⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (hf'.continuousOn (s := Icc 0 T))
  have hK'0 : 0 ≤ K' := (norm_nonneg _).trans (hK' 0 ⟨le_rfl, hT.le⟩)
  have hcyl : MeasurableSet (Ioo 0 T ×ˢ Ω) := measurableSet_Ioo.prod hΩm
  have hmem : ∀ᵐ p ∂(volume.restrict (Ioo 0 T ×ˢ Ω)), p ∈ Ioo 0 T ×ˢ Ω :=
    ae_restrict_mem hcyl
  have hvol : volume Ω ^ (1 / ENNReal.toReal (2 : ℝ≥0∞)) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) hΩ
  have hslice : ∀ c : ℝ, eLpNorm (fun _ : E d => c) 2 (volume.restrict Ω) =
      ‖c‖ₑ * volume Ω ^ (1 / ENNReal.toReal (2 : ℝ≥0∞)) := fun c => by
    rw [eLpNorm_const' _ (by norm_num) (by norm_num), Measure.restrict_apply_univ]
  refine ⟨fun _ _ _ => 0, ?_⟩
  refine
    { spatialWeakGradient := ⟨?_, fun _ => MemLp.zero', ae_of_all _ fun t i => ?_⟩
      essBdd := ?_
      timeDeriv_bound := ?_
      memLp_slice := fun t _ => memLp_const (f t)
      continuous_slice := fun s _ => ?_
      initial := ae_restrict_of_forall_mem hΩm fun x hx => (hu₀ x hx).symm
      reaction_integrable := ?_
      weak_eq := fun φ hφ => ?_ }
  · refine MemLp.of_bound (hfc.comp continuous_fst).aestronglyMeasurable K ?_
    filter_upwards [hmem] with p hp
    exact hK p.1 (Ioo_subset_Icc_self hp.1)
  · exact isWeakPartialDerivOn_const i (f t)
  · refine ⟨ENNReal.ofReal K * volume Ω ^ (1 / ENNReal.toReal (2 : ℝ≥0∞)),
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvol, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [hslice, ← ofReal_norm]
    gcongr
    exact hK t (Ioo_subset_Icc_self ht)
  · refine ⟨K' * √((volume.restrict (Ioo 0 T ×ˢ Ω)).real univ), fun φ hφ => ?_⟩
    rw [integral_cylinder_mul_timeDeriv hf hf' hT hφ, abs_neg]
    have hφc : Continuous (uncurry φ) := hφ.1.continuous
    have hφL2 : MemLp (fun p : ℝ × E d => φ p.1 p.2) 2 (volume.restrict (Ioo 0 T ×ˢ Ω)) :=
      (hφc.memLp_of_hasCompactSupport (μ := volume) hφ.2.1).restrict _
    have hG : (fun p : ℝ × E d => φ p.1 p.2 ^ 2 + ∑ i, partialDeriv i (φ p.1) p.2 ^ 2) =
        fun p => uncurry φ p ^ 2 +
          ∑ i, fderiv ℝ (uncurry φ) p (0, EuclideanSpace.single i 1) ^ 2 := by
      funext p
      simp only [partialDeriv_slice_eq hφ.differentiable]
      rfl
    have hGc : Continuous fun p : ℝ × E d => uncurry φ p ^ 2 +
        ∑ i, fderiv ℝ (uncurry φ) p (0, EuclideanSpace.single i 1) ^ 2 :=
      (hφc.pow 2).add (continuous_finsetSum _ fun i _ =>
        (hφ.continuous_fderiv_apply (0, EuclideanSpace.single i 1)).pow 2)
    have hGcs : HasCompactSupport fun p : ℝ × E d => uncurry φ p ^ 2 +
        ∑ i, fderiv ℝ (uncurry φ) p (0, EuclideanSpace.single i 1) ^ 2 := by
      refine hφ.2.1.mono' fun p hp => ?_
      by_contra hpt
      have h0 : uncurry φ p = 0 := image_eq_zero_of_notMem_tsupport hpt
      have h1 : fderiv ℝ (uncurry φ) p = 0 := by
        by_contra h
        exact hpt (support_fderiv_subset ℝ (mem_support.2 h))
      exact hp (by simp [h0, h1])
    calc |∫ p in Ioo 0 T ×ˢ Ω, f' p.1 * φ p.1 p.2|
        ≤ ∫ p in Ioo 0 T ×ˢ Ω, |f' p.1 * φ p.1 p.2| := abs_integral_le_integral_abs
      _ ≤ ∫ p in Ioo 0 T ×ˢ Ω, K' * |φ p.1 p.2| := by
          refine integral_mono_ae
            (integrableOn_mul_of_hasCompactSupport hf' hφc hφ.2.1 _).abs
            ((hφL2.integrable one_le_two).abs.const_mul K') ?_
          filter_upwards [hmem] with p hp
          rw [abs_mul]
          gcongr
          simpa [Real.norm_eq_abs] using hK' p.1 (Ioo_subset_Icc_self hp.1)
      _ = K' * ∫ p in Ioo 0 T ×ˢ Ω, |φ p.1 p.2| := integral_const_mul _ _
      _ ≤ K' * (√((volume.restrict (Ioo 0 T ×ˢ Ω)).real univ) *
            √(∫ p in Ioo 0 T ×ˢ Ω, φ p.1 p.2 ^ 2)) := by
          gcongr
          exact integral_abs_le_sqrt hφL2
      _ ≤ K' * √((volume.restrict (Ioo 0 T ×ˢ Ω)).real univ) *
            √(∫ p in Ioo 0 T ×ˢ Ω, (φ p.1 p.2 ^ 2 + ∑ i, partialDeriv i (φ p.1) p.2 ^ 2)) := by
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)) hK'0
          rw [hG]
          refine integral_mono hφL2.integrable_sq
            (hGc.integrable_of_hasCompactSupport hGcs).integrableOn fun p => ?_
          simp only [uncurry]
          have : 0 ≤ ∑ i, fderiv ℝ (uncurry φ) p (0, EuclideanSpace.single i 1) ^ 2 :=
            Finset.sum_nonneg fun i _ => sq_nonneg _
          linarith
  · change Tendsto (fun t => eLpNorm ((fun _ : E d => f t) - fun _ => f s) 2 (volume.restrict Ω))
      (𝓝[Icc 0 T] s) (𝓝 0)
    simp only [Pi.sub_def, hslice]
    have h0 : Tendsto (fun t => ‖f t - f s‖ₑ) (𝓝[Icc 0 T] s) (𝓝 0) := by
      have := (continuous_eNorm.tendsto (f s - f s)).comp ((hfc.tendsto s).sub_const (f s))
      simpa [Function.comp_def] using this.mono_left nhdsWithin_le_nhds
    simpa using ENNReal.Tendsto.mul_const h0 (Or.inr hvol)
  · refine (IntegrableOn.congr_fun (f := fun p : ℝ × E d => f' p.1) ?_ ?_ hcyl)
    · refine integrable_of_ae_abs_le (hf'.comp continuous_fst).aestronglyMeasurable
        (C := K') ?_
      filter_upwards [hmem] with p hp
      simpa [Real.norm_eq_abs] using hK' p.1 (Ioo_subset_Icc_self hp.1)
    · intro p hp
      exact (hF p.1 hp.1 p.2 hp.2).symm
  · simp only [zero_mul, Finset.sum_const_zero, mul_zero, add_zero, neg_mul]
    rw [integral_neg, integral_cylinder_mul_timeDeriv hf hf' hT hφ, neg_neg]
    refine setIntegral_congr_fun hcyl fun p hp => ?_
    simp only [hF p.1 hp.1 p.2 hp.2]

/-- **Constant weak solutions `0` and `1`.** On a measurable `Ω` of finite measure and for
`T > 0`, the constants `u ≡ 0` and `u ≡ 1` are weak solutions of the Fisher–KPP model with initial
data `u₀ ≡ 0` and `u₀ ≡ 1`, for every diffusivity `D` and every growth rate `a`, of either sign:
the reaction `a u (1 − u)` vanishes at both. So the biologically relevant range `0 ≤ u ≤ 1` is
bounded by two solutions, and for an initially tumour-free brain (`u₀ ≡ 0`) the tumour-free state
`u ≡ 0`, with tumour burden `0`, is a weak solution under every dose.

Source: M. Chugunova, H. Ji, R. Taranets, N. Vasylyeva, *Analysis of a radiotherapy model for
brain tumors*, arXiv:2409.17903v1 (2024), (1.1)–(1.3), Definition 3.1 and Remark 3.2. -/
theorem isFisherKPPWeakSolution_const {Ω : Set (E d)} (hΩm : MeasurableSet Ω)
    (hΩ : volume Ω ≠ ∞) (D : E d → ℝ) (a : ℝ → E d → ℝ) {T : ℝ} (hT : 0 < T) {c : ℝ}
    (hc : c = 0 ∨ c = 1) : IsFisherKPPWeakSolution Ω D a (fun _ => c) T (fun _ _ => c) :=
  isNeumannWeakSolution_of_spaceHomogeneous hΩm hΩ hT (f := fun _ => c) (f' := fun _ => 0)
    (fun _ => hasDerivAt_const _ _) continuous_const
    (fun t _ x _ => by rcases hc with rfl | rfl <;> simp) (fun _ _ => rfl)

/-! ### Admissible doses -/

/-- **When admissible doses exist (8.3).** Let `Ω` have positive finite measure `|Ω|`, and let
`T > 0`, `M > 0` and `Γ > 0`. Then some dose `R` is admissible on `Ω_T` (`0 ≤ R ≤ M`,
`∫∫_{Ω_T} R = Γ`) exactly when `Γ / M ≤ T |Ω|`; the constant dose `Γ / (T |Ω|)` is then one.

Source: M. Chugunova, H. Ji, R. Taranets, N. Vasylyeva, *Analysis of a radiotherapy model for
brain tumors*, arXiv:2409.17903v1 (2024), (8.2) and (8.3). -/
theorem exists_isAdmissibleDose_iff {Ω : Set (E d)} (hΩ0 : volume Ω ≠ 0) (hΩ : volume Ω ≠ ∞)
    {T M Γ : ℝ} (hT : 0 < T) (hM : 0 < M) (hΓ : 0 < Γ) :
    (∃ R, IsAdmissibleDose Ω T M Γ R) ↔ Γ / M ≤ T * volume.real Ω := by
  have := isFiniteMeasure_cylinder hΩ T
  have hvol := measureReal_cylinder (Ω := Ω) hT.le
  have hΩpos : 0 < volume.real Ω := ENNReal.toReal_pos hΩ0 hΩ
  constructor
  · rintro ⟨R, hRm, hRb, hRi⟩
    have hle : Γ ≤ M * (T * volume.real Ω) := by
      rw [← hRi, ← hvol]
      calc ∫ p in Ioo 0 T ×ˢ Ω, R p.1 p.2 ≤ ∫ _ in Ioo 0 T ×ˢ Ω, M :=
            integral_mono_ae (hRm.integrable le_top) (integrable_const M)
              (hRb.mono fun p hp => hp.2)
        _ = M * (volume.restrict (Ioo 0 T ×ˢ Ω)).real univ := by
            rw [integral_const, smul_eq_mul, mul_comm]
    rw [div_le_iff₀ hM]
    linarith
  · intro h
    rw [div_le_iff₀ hM] at h
    refine ⟨fun _ _ => Γ / (T * volume.real Ω), memLp_const _,
      ae_of_all _ fun p => ⟨by positivity, ?_⟩, ?_⟩
    · rw [div_le_iff₀ (by positivity)]
      linarith
    · rw [integral_const, smul_eq_mul, hvol]
      field_simp

/-- **The admissible doses form a convex set.** For `Ω` of finite measure and any `T`, `M`, `Γ`,
the set of doses `R ∈ L^∞(Ω_T)` with `0 ≤ R ≤ M` almost everywhere and `∫∫_{Ω_T} R = Γ` is convex.

Source: M. Chugunova, H. Ji, R. Taranets, N. Vasylyeva, *Analysis of a radiotherapy model for
brain tumors*, arXiv:2409.17903v1 (2024), (8.2) and the proof of Theorem 8.2 ("the set `U` is
convex"). -/
theorem convex_setOf_isAdmissibleDose {Ω : Set (E d)} (hΩ : volume Ω ≠ ∞) (T M Γ : ℝ) :
    Convex ℝ {R : ℝ → E d → ℝ | IsAdmissibleDose Ω T M Γ R} := by
  have := isFiniteMeasure_cylinder hΩ T
  intro R₁ h₁ R₂ h₂ a b ha hb hab
  obtain ⟨m₁, b₁, i₁⟩ := h₁
  obtain ⟨m₂, b₂, i₂⟩ := h₂
  have hu : uncurry (a • R₁ + b • R₂) = a • uncurry R₁ + b • uncurry R₂ := by
    funext p
    simp [uncurry]
  refine ⟨?_, ?_, ?_⟩
  · rw [hu]
    exact (m₁.const_smul a).add (m₂.const_smul b)
  · filter_upwards [b₁, b₂] with p hp₁ hp₂
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine ⟨add_nonneg (mul_nonneg ha hp₁.1) (mul_nonneg hb hp₂.1), ?_⟩
    calc a * R₁ p.1 p.2 + b * R₂ p.1 p.2 ≤ a * M + b * M :=
          add_le_add (mul_le_mul_of_nonneg_left hp₁.2 ha) (mul_le_mul_of_nonneg_left hp₂.2 hb)
      _ = M := by rw [← add_mul, hab, one_mul]
  · have e : ∀ p : ℝ × E d, (a • R₁ + b • R₂) p.1 p.2 = a * R₁ p.1 p.2 + b * R₂ p.1 p.2 :=
      fun p => by simp
    have hi₁ : Integrable (fun p : ℝ × E d => a * R₁ p.1 p.2) (volume.restrict (Ioo 0 T ×ˢ Ω)) :=
      (m₁.integrable le_top).const_mul a
    have hi₂ : Integrable (fun p : ℝ × E d => b * R₂ p.1 p.2) (volume.restrict (Ioo 0 T ×ˢ Ω)) :=
      (m₂.integrable le_top).const_mul b
    simp_rw [e]
    rw [integral_add hi₁ hi₂, integral_const_mul, integral_const_mul, i₁, i₂, ← add_mul, hab,
      one_mul]

/-- **Bounds on the net growth rate.** For `ρ ≥ 0` and an admissible dose `R` (`0 ≤ R ≤ M`), the
net growth rate `a = ρ − R` satisfies `|a| ≤ ρ + M` almost everywhere on `Ω_T`, so
`‖a‖_{L^∞(Ω_T)} ≤ ρ + M`; and if `M ≤ ρ`, then `a ≥ 0` almost everywhere on `Ω_T`.

Source: M. Chugunova, H. Ji, R. Taranets, N. Vasylyeva, *Analysis of a radiotherapy model for
brain tumors*, arXiv:2409.17903v1 (2024), Section 8, the estimate `‖a‖_{L^∞(Ω_T)} ≤ M + ρ` in the
proof of Theorem 8.1 and the remark after (8.4) that `M ≤ ρ` makes `a` nonnegative. -/
theorem growthRate_bounds {Ω : Set (E d)} {T M Γ ρ : ℝ} {R : ℝ → E d → ℝ} (hρ : 0 ≤ ρ)
    (hR : IsAdmissibleDose Ω T M Γ R) :
    (∀ᵐ p ∂(volume.restrict (Ioo 0 T ×ˢ Ω)), |ρ - R p.1 p.2| ≤ ρ + M) ∧
      (M ≤ ρ → ∀ᵐ p ∂(volume.restrict (Ioo 0 T ×ˢ Ω)), 0 ≤ ρ - R p.1 p.2) :=
  ⟨hR.2.1.mono fun p hp => abs_le.2 ⟨by linarith [hp.1, hp.2], by linarith [hp.1, hp.2]⟩,
    fun hMρ => hR.2.1.mono fun p hp => by linarith [hp.2]⟩

/-- **Bounds on the switching function.** If `Φ ≥ 0` and `0 ≤ u ≤ 1` at a point `(x, t)`, then the
switching function `g = Φ u (u − 1)` satisfies `−Φ / 4 ≤ g ≤ 0` there, and `g < 0` when moreover
`Φ > 0` and `0 < u < 1`. With `Φ ≤ C_Φ` this gives the bounds `−C_Φ / 4 ≤ g < 0` of the source.

Source: M. Chugunova, H. Ji, R. Taranets, N. Vasylyeva, *Analysis of a radiotherapy model for
brain tumors*, arXiv:2409.17903v1 (2024), Proposition 8.2 and its proof
(`0 < u*(1 − u*) ≤ 1/4`). -/
theorem switchingFunction_bounds {Φ u : ℝ → E d → ℝ} {t : ℝ} {x : E d} (hΦ : 0 ≤ Φ t x)
    (hu0 : 0 ≤ u t x) (hu1 : u t x ≤ 1) :
    -Φ t x / 4 ≤ switchingFunction Φ u t x ∧ switchingFunction Φ u t x ≤ 0 ∧
      (0 < Φ t x → 0 < u t x → u t x < 1 → switchingFunction Φ u t x < 0) := by
  unfold switchingFunction
  refine ⟨?_, ?_, fun hΦ' hu0' hu1' => ?_⟩
  · nlinarith [mul_nonneg hΦ (sq_nonneg (u t x - 1 / 2))]
  · nlinarith [mul_nonneg (mul_nonneg hΦ hu0) (sub_nonneg.2 hu1)]
  · nlinarith [mul_pos (mul_pos hΦ' hu0') (sub_pos.2 hu1')]

/-! ### The threshold (bathtub) form of a minimizing dose -/

/-- Exchange step: moving dose from where the weight is large to where it is small lowers the
cost, so at a minimizer no dose sits above level `hi` while room is left below level `lo < hi`. -/
private lemma measure_eq_zero_or_measure_eq_zero_of_minimizes {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {M : ℝ} {R g : α → ℝ} (hR : Measurable R)
    (hg : Measurable g) {K : ℝ} (hRb : ∀ᵐ x ∂μ, 0 ≤ R x ∧ R x ≤ M) (hgK : ∀ᵐ x ∂μ, |g x| ≤ K)
    (hmin : ∀ R' : α → ℝ, Measurable R' → (∀ᵐ x ∂μ, 0 ≤ R' x ∧ R' x ≤ M) →
      ∫ x, R' x ∂μ = ∫ x, R x ∂μ → ∫ x, R x * g x ∂μ ≤ ∫ x, R' x * g x ∂μ)
    {lo hi : ℝ} (hlh : lo < hi) :
    μ {x | R x < M ∧ g x < lo} = 0 ∨ μ {x | 0 < R x ∧ hi < g x} = 0 := by
  by_contra! h
  obtain ⟨hA, hB⟩ := h
  obtain ⟨n, hn⟩ : ∃ n : ℕ, μ {x | R x < M - 1 / (n + 1) ∧ g x < lo} ≠ 0 := by
    by_contra! H
    refine hA (measure_mono_null (fun x hx => ?_) (measure_iUnion_null H))
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hx.1)
    exact mem_iUnion.2 ⟨n, by linarith, hx.2⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, μ {x | 1 / (m + 1) < R x ∧ hi < g x} ≠ 0 := by
    by_contra! H
    refine hB (measure_mono_null (fun x hx => ?_) (measure_iUnion_null H))
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hx.1
    exact mem_iUnion.2 ⟨m, hm, hx.2⟩
  set A := {x | R x < M - 1 / (n + 1) ∧ g x < lo}
  set B := {x | 1 / (m + 1) < R x ∧ hi < g x}
  have hAm : MeasurableSet A := (measurableSet_lt hR measurable_const).inter
    (measurableSet_lt hg measurable_const)
  have hBm : MeasurableSet B := (measurableSet_lt measurable_const hR).inter
    (measurableSet_lt measurable_const hg)
  have hAB : ∀ x ∈ A, x ∉ B := fun x hxA hxB => by linarith [hxA.2, hxB.2]
  set δ : ℝ := min (1 / (n + 1)) (1 / (m + 1))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  set a := μ.real A
  set b := μ.real B
  have ha : 0 < a := ENNReal.toReal_pos hn (measure_ne_top μ A)
  have hb : 0 < b := ENNReal.toReal_pos hm (measure_ne_top μ B)
  set c := δ * min a b
  have hc : 0 < c := mul_pos hδ (lt_min ha hb)
  have hcA : c / a ≤ δ := by
    rw [div_le_iff₀ ha]
    exact mul_le_mul_of_nonneg_left (min_le_left a b) hδ.le
  have hcB : c / b ≤ δ := by
    rw [div_le_iff₀ hb]
    exact mul_le_mul_of_nonneg_left (min_le_right a b) hδ.le
  have hcA0 : 0 ≤ c / a := (div_pos hc ha).le
  have hcB0 : 0 ≤ c / b := (div_pos hc hb).le
  set R' : α → ℝ := fun x => R x + A.indicator (fun _ => c / a) x - B.indicator (fun _ => c / b) x
  have hR'm : Measurable R' :=
    (hR.add (measurable_const.indicator hAm)).sub (measurable_const.indicator hBm)
  have hRint : Integrable R μ :=
    integrable_of_ae_abs_le hR.aestronglyMeasurable (C := |M|)
      (hRb.mono fun x hx => by rw [abs_of_nonneg hx.1]; exact hx.2.trans (le_abs_self M))
  have hgint : Integrable g μ := integrable_of_ae_abs_le hg.aestronglyMeasurable hgK
  have hRgint : Integrable (fun x => R x * g x) μ :=
    integrable_of_ae_abs_le (hR.mul hg).aestronglyMeasurable (C := |M| * K)
      (by
        filter_upwards [hRb, hgK] with x hx hxg
        rw [abs_mul, abs_of_nonneg hx.1]
        exact mul_le_mul (hx.2.trans (le_abs_self M)) hxg (abs_nonneg _) (abs_nonneg _))
  have hIA : Integrable (A.indicator fun _ => c / a) μ := (integrable_const _).indicator hAm
  have hIB : Integrable (B.indicator fun _ => c / b) μ := (integrable_const _).indicator hBm
  have hIAg : Integrable (A.indicator g) μ := hgint.indicator hAm
  have hIBg : Integrable (B.indicator g) μ := hgint.indicator hBm
  have hR'b : ∀ᵐ x ∂μ, 0 ≤ R' x ∧ R' x ≤ M := by
    filter_upwards [hRb] with x hx
    by_cases hxA : x ∈ A
    · have hxB := hAB x hxA
      simp only [R', indicator_of_mem hxA, indicator_of_notMem hxB]
      have h1 : R x < M - 1 / (n + 1) := hxA.1
      have h2 : δ ≤ 1 / (n + 1) := min_le_left _ _
      constructor <;> linarith
    · by_cases hxB : x ∈ B
      · simp only [R', indicator_of_notMem hxA, indicator_of_mem hxB]
        have h1 : 1 / (m + 1) < R x := hxB.1
        have h2 : δ ≤ 1 / (m + 1) := min_le_right _ _
        constructor <;> linarith
      · simp only [R', indicator_of_notMem hxA, indicator_of_notMem hxB]
        constructor <;> linarith [hx.1, hx.2]
  have hR'int : ∫ x, R' x ∂μ = ∫ x, R x ∂μ := by
    have hRA : Integrable (fun x => R x + A.indicator (fun _ => c / a) x) μ := hRint.add hIA
    simp only [R']
    rw [integral_sub hRA hIB, integral_add hRint hIA,
      integral_indicator_const _ hAm, integral_indicator_const _ hBm, smul_eq_mul, smul_eq_mul]
    change ∫ x, R x ∂μ + a * (c / a) - b * (c / b) = ∫ x, R x ∂μ
    rw [mul_div_cancel₀ c ha.ne', mul_div_cancel₀ c hb.ne']
    ring
  have hR'g : ∀ x, R' x * g x = R x * g x + c / a * A.indicator g x - c / b * B.indicator g x := by
    intro x
    simp only [R']
    by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [hxA, hxB] <;> ring
  have hA_le : ∫ x in A, g x ∂μ ≤ lo * a := by
    calc ∫ x in A, g x ∂μ ≤ ∫ _ in A, lo ∂μ :=
          setIntegral_mono_on hgint.integrableOn (integrable_const lo).integrableOn hAm
            fun x hx => hx.2.le
      _ = lo * a := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hB_ge : hi * b ≤ ∫ x in B, g x ∂μ := by
    calc hi * b = ∫ _ in B, hi ∂μ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ x in B, g x ∂μ :=
          setIntegral_mono_on (integrable_const hi).integrableOn hgint.integrableOn hBm
            fun x hx => hx.2.le
  have key := hmin R' hR'm hR'b hR'int
  simp only [hR'g] at key
  have hX : Integrable (fun x => R x * g x + c / a * A.indicator g x) μ :=
    hRgint.add (hIAg.const_mul _)
  have hY : Integrable (fun x => c / b * B.indicator g x) μ := hIBg.const_mul _
  rw [integral_sub hX hY,
    integral_add hRgint (hIAg.const_mul _), integral_const_mul, integral_const_mul,
    integral_indicator hAm, integral_indicator hBm] at key
  have e1 : c / a * ∫ x in A, g x ∂μ ≤ c / a * (lo * a) := mul_le_mul_of_nonneg_left hA_le hcA0
  have e2 : c / b * (hi * b) ≤ c / b * ∫ x in B, g x ∂μ := mul_le_mul_of_nonneg_left hB_ge hcB0
  have e3 : c / a * (lo * a) = c * lo := by field_simp
  have e4 : c / b * (hi * b) = c * hi := by field_simp
  nlinarith

private lemma exists_threshold_of_minimizes_aux {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {M : ℝ} {R g : α → ℝ} (hR : Measurable R)
    (hg : Measurable g) {K : ℝ} (hRb : ∀ᵐ x ∂μ, 0 ≤ R x ∧ R x ≤ M) (hgK : ∀ᵐ x ∂μ, |g x| ≤ K)
    (hmin : ∀ R' : α → ℝ, Measurable R' → (∀ᵐ x ∂μ, 0 ≤ R' x ∧ R' x ≤ M) →
      ∫ x, R' x ∂μ = ∫ x, R x ∂μ → ∫ x, R x * g x ∂μ ≤ ∫ x, R' x * g x ∂μ) :
    ∃ κ : ℝ, (∀ᵐ x ∂μ, g x < κ → R x = M) ∧ (∀ᵐ x ∂μ, κ < g x → R x = 0) := by
  have hlow : μ {x | g x < -|K|} = 0 := measure_eq_zero_iff_ae_notMem.2 <|
    hgK.mono fun x hx (h : g x < -|K|) => by linarith [abs_le.1 hx, le_abs_self K]
  have hhigh : μ {x | |K| < g x} = 0 := measure_eq_zero_iff_ae_notMem.2 <|
    hgK.mono fun x hx (h : |K| < g x) => by linarith [abs_le.1 hx, le_abs_self K]
  set L : Set ℝ := {l : ℝ | -|K| ≤ l ∧ μ {x | 0 < R x ∧ l < g x} = 0}
  have memL : ∀ l, l ∈ L ↔ -|K| ≤ l ∧ μ {x | 0 < R x ∧ l < g x} = 0 := fun l => Iff.rfl
  have hKL : |K| ∈ L :=
    (memL _).2 ⟨by linarith [abs_nonneg K], measure_mono_null (fun x hx => hx.2) hhigh⟩
  have hbdd : BddBelow L := ⟨-|K|, fun l hl => ((memL l).1 hl).1⟩
  set κ := sInf L
  have hκ1 : μ {x | 0 < R x ∧ κ < g x} = 0 := by
    refine measure_mono_null (fun x hx => ?_)
      (measure_iUnion_null fun n : ℕ => (?_ : μ {x | 0 < R x ∧ κ + 1 / (n + 1) < g x} = 0))
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hx.2)
      exact mem_iUnion.2 ⟨n, hx.1, by linarith⟩
    · have hpos : (0 : ℝ) < 1 / (n + 1) := by positivity
      obtain ⟨l, hlL, hl⟩ := exists_lt_of_csInf_lt ⟨_, hKL⟩ (show sInf L < κ + 1 / (n + 1) by
        linarith)
      refine measure_mono_null ?_ ((memL l).1 hlL).2
      intro x hx
      exact ⟨hx.1, by linarith [hx.2]⟩
  have hκ2 : μ {x | R x < M ∧ g x < κ} = 0 := by
    by_contra hne
    obtain ⟨n, hn⟩ : ∃ n : ℕ, μ {x | R x < M ∧ g x < κ - 1 / (n + 1)} ≠ 0 := by
      by_contra! H
      refine hne (measure_mono_null (fun x hx => ?_) (measure_iUnion_null H))
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hx.2)
      exact mem_iUnion.2 ⟨n, hx.1, by linarith⟩
    have hpos : (0 : ℝ) < 1 / (n + 1) := by positivity
    have hpos2 : (0 : ℝ) < 1 / (2 * (n + 1)) := by positivity
    have hlt : 1 / (2 * ((n : ℝ) + 1)) < 1 / (n + 1) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith
    rcases measure_eq_zero_or_measure_eq_zero_of_minimizes hR hg hRb hgK hmin
        (lo := κ - 1 / (n + 1)) (hi := κ - 1 / (2 * (n + 1))) (by linarith) with h | h
    · exact hn h
    · by_cases hK' : -|K| ≤ κ - 1 / (2 * (n + 1))
      · have := csInf_le hbdd ((memL (κ - 1 / (2 * (n + 1)))).2 ⟨hK', h⟩)
        linarith
      · exact hn (measure_mono_null (fun x hx => show g x < -|K| by
          have : g x < κ - 1 / (n + 1) := hx.2
          linarith) hlow)
  refine ⟨κ, ?_, ?_⟩
  · filter_upwards [hRb, measure_eq_zero_iff_ae_notMem.1 hκ2] with x hx hx' hgx
    by_contra hne
    exact hx' ⟨lt_of_le_of_ne hx.2 hne, hgx⟩
  · filter_upwards [hRb, measure_eq_zero_iff_ae_notMem.1 hκ1] with x hx hx' hgx
    exact le_antisymm (not_lt.1 fun h => hx' ⟨h, hgx⟩) hx.1

/-- **Threshold structure of a minimizing dose (bathtub principle).** Let `Ω` have finite measure,
let `R` be an admissible dose on `Ω_T` (`0 ≤ R ≤ M`, `∫∫_{Ω_T} R = Γ`), and let
`g ∈ L^∞(Ω_T)`. If `R` minimizes the linear functional `R' ↦ ∫∫_{Ω_T} R' g` over the admissible
doses, then there is a threshold `κ` with `R = M` almost everywhere on `{g < κ}` and `R = 0`
almost everywhere on `{g > κ}`; if moreover the level set `{g = κ}` is null, then `R` is
bang-bang: `R ∈ {0, M}` almost everywhere on `Ω_T`. Applied to the switching function
`g = Φ u* (u* − 1)` of the necessary optimality condition, this is the threshold form of an
optimal radiotherapy dose: the full rate `M` goes where `Φ u* (1 − u*)` is largest, within the
total-dose budget.

Source: M. Chugunova, H. Ji, R. Taranets, N. Vasylyeva, *Analysis of a radiotherapy model for
brain tumors*, arXiv:2409.17903v1 (2024), Theorem 8.3 and its proof (the bathtub principle,
E. H. Lieb and M. Loss, *Analysis*, 2nd ed., AMS (2001), Theorem 1.14). -/
theorem exists_threshold_of_minimizes {Ω : Set (E d)} {T M Γ : ℝ} {R g : ℝ → E d → ℝ}
    (hΩ : volume Ω ≠ ∞) (hR : IsAdmissibleDose Ω T M Γ R)
    (hg : MemLp (uncurry g) ∞ (volume.restrict (Ioo 0 T ×ˢ Ω)))
    (hmin : ∀ R', IsAdmissibleDose Ω T M Γ R' →
      ∫ p in Ioo 0 T ×ˢ Ω, R p.1 p.2 * g p.1 p.2 ≤ ∫ p in Ioo 0 T ×ˢ Ω, R' p.1 p.2 * g p.1 p.2) :
    ∃ κ : ℝ, (∀ᵐ p ∂(volume.restrict (Ioo 0 T ×ˢ Ω)), g p.1 p.2 < κ → R p.1 p.2 = M) ∧
      (∀ᵐ p ∂(volume.restrict (Ioo 0 T ×ˢ Ω)), κ < g p.1 p.2 → R p.1 p.2 = 0) ∧
      (volume.restrict (Ioo 0 T ×ˢ Ω) {p | g p.1 p.2 = κ} = 0 →
        ∀ᵐ p ∂(volume.restrict (Ioo 0 T ×ˢ Ω)), R p.1 p.2 = 0 ∨ R p.1 p.2 = M) := by
  set μ := volume.restrict (Ioo 0 T ×ˢ Ω)
  have := isFiniteMeasure_cylinder hΩ T
  obtain ⟨hRm, hRb, hRi⟩ := hR
  set R₀ := hRm.aestronglyMeasurable.aemeasurable.mk (uncurry R)
  have hR₀ : Measurable R₀ := hRm.aestronglyMeasurable.aemeasurable.measurable_mk
  have hRR₀ : uncurry R =ᵐ[μ] R₀ := hRm.aestronglyMeasurable.aemeasurable.ae_eq_mk
  set g₀ := hg.aestronglyMeasurable.aemeasurable.mk (uncurry g)
  have hg₀ : Measurable g₀ := hg.aestronglyMeasurable.aemeasurable.measurable_mk
  have hgg₀ : uncurry g =ᵐ[μ] g₀ := hg.aestronglyMeasurable.aemeasurable.ae_eq_mk
  have hgK : ∀ᵐ p ∂μ, |g₀ p| ≤ (eLpNorm (uncurry g) ∞ μ).toReal := by
    filter_upwards [ae_le_eLpNormEssSup (f := uncurry g) (μ := μ), hgg₀] with p hp hpe
    rw [← hpe, ← ENNReal.ofReal_le_iff_le_toReal hg.eLpNorm_lt_top.ne, ← Real.eNorm_eq_ofReal_abs]
    exact hp.trans eLpNormEssSup_le_eLpNorm_top
  have hRb₀ : ∀ᵐ p ∂μ, 0 ≤ R₀ p ∧ R₀ p ≤ M := by
    filter_upwards [hRb, hRR₀] with p hp hpe
    rw [← hpe]
    exact hp
  have hint₀ : ∫ p, R₀ p ∂μ = Γ := by
    rw [← hRi]
    exact integral_congr_ae hRR₀.symm
  have hmin₀ : ∀ R' : ℝ × E d → ℝ, Measurable R' → (∀ᵐ p ∂μ, 0 ≤ R' p ∧ R' p ≤ M) →
      ∫ p, R' p ∂μ = ∫ p, R₀ p ∂μ → ∫ p, R₀ p * g₀ p ∂μ ≤ ∫ p, R' p * g₀ p ∂μ := by
    intro R' hR'm hR'b hR'i
    have hadm : IsAdmissibleDose Ω T M Γ (Function.curry R') := by
      refine ⟨?_, ?_, ?_⟩
      · rw [uncurry_curry]
        exact memLp_top_of_bound hR'm.aestronglyMeasurable |M| (hR'b.mono fun p hp => by
          rw [Real.norm_eq_abs, abs_of_nonneg hp.1]
          exact hp.2.trans (le_abs_self M))
      · simpa [Function.curry] using hR'b
      · rw [← hint₀, ← hR'i]
        rfl
    have h := hmin (Function.curry R') hadm
    have e1 : ∫ p, R₀ p * g₀ p ∂μ = ∫ p in Ioo 0 T ×ˢ Ω, R p.1 p.2 * g p.1 p.2 :=
      integral_congr_ae ((hRR₀.mul hgg₀).symm)
    have e2 : ∫ p, R' p * g₀ p ∂μ =
        ∫ p in Ioo 0 T ×ˢ Ω, Function.curry R' p.1 p.2 * g p.1 p.2 := by
      refine integral_congr_ae ?_
      filter_upwards [hgg₀] with p hp
      rw [← hp]
      rfl
    rw [e1, e2]
    exact h
  obtain ⟨κ, h1, h2⟩ :=
    exists_threshold_of_minimizes_aux hR₀ hg₀ hRb₀ hgK hmin₀
  have h1' : ∀ᵐ p ∂μ, g p.1 p.2 < κ → R p.1 p.2 = M := by
    filter_upwards [h1, hRR₀, hgg₀] with p hp hpR hpg
    intro hlt
    have := hp (by rw [← hpg]; exact hlt)
    rw [← hpR] at this
    exact this
  have h2' : ∀ᵐ p ∂μ, κ < g p.1 p.2 → R p.1 p.2 = 0 := by
    filter_upwards [h2, hRR₀, hgg₀] with p hp hpR hpg
    intro hlt
    have := hp (by rw [← hpg]; exact hlt)
    rw [← hpR] at this
    exact this
  refine ⟨κ, h1', h2', fun hnull => ?_⟩
  filter_upwards [h1', h2', measure_eq_zero_iff_ae_notMem.1 hnull] with p hp1 hp2 hp3
  rcases lt_trichotomy (g p.1 p.2) κ with h | h | h
  · exact Or.inr (hp1 h)
  · exact absurd h hp3
  · exact Or.inl (hp2 h)

end Domains.Biology.CancerGenomics.FisherKPPRadiotherapy
