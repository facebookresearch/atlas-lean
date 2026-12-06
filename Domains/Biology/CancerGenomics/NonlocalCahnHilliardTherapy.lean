/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Order.CompletePartialOrder

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Non-local Cahn–Hilliard tumour growth with optimal therapy

Fornoni's non-local Cahn–Hilliard–reaction–diffusion tumour model on a bounded domain
`Ω ⊆ ℝᴺ` over `Q_T = (0, T) × Ω`, for the tumour phase `φ`, its chemical potential `μ` and the
nutrient `σ`, with a cytotoxic control `u` and a nutrient control `v`:

  `∂ₜφ - Δμ = P(φ)(σ + χ(1 - φ) - μ) - h(φ) u`,
  `μ = A F'(φ) + B a φ - B J ∗ φ - χ σ`,
  `∂ₜσ - Δσ + χ Δφ = -P(φ)(σ + χ(1 - φ) - μ) + v`,

with `∂ₙμ = ∂ₙ(σ - χφ) = 0` on `∂Ω`, where `(J ∗ f)(x) = ∫_Ω J(x - y) f(y) dy` and `a = J ∗ 1`.

This module defines the model data (`Model`), the hypotheses A1–A7, B1–B4, B7 and C1–C4 of the
source (B5, B6 and C5 enter as hypotheses on the controls and initial data), the
Sobolev, Sobolev–Slobodeckij, weighted maximal-regularity, strong and weak regularity classes,
the variational, strong and maximal regular solutions of the state system, the linearised and
adjoint systems, the tracking cost `cost`, the box-constrained admissible controls
(`admissible`) and optimal controls (`IsOptimalControl`). It proves the structural facts that
need no PDE theory: the symmetry of the non-local operator and the non-local interaction energy
identity, the strong monotonicity of the local part of the chemical potential under A3,
nonnegativity of the cost, convexity of the admissible sets, and the equivalence of the
first-order variational inequality with the pointwise projection formula for the optimal
therapy. The deferred well-posedness, differentiability and optimality theorems are in
`WantedExt.Biology.CancerGenomics.NonlocalCahnHilliardTherapyWanted`.

## Conventions

* Space-time fields are curried, `f t x`, and integrated over the cylinder as `uncurry f`
  against `cylinder Ω τ`, the product of Lebesgue measure on `(0, τ)` and on `Ω`.
* Weak derivatives are tested with smooth compactly supported functions. Variational equations
  test with smooth compactly supported functions on `ℝᴺ` that need not vanish on `∂Ω`, which is
  how the homogeneous Neumann conditions enter; the source tests with `ζ ∈ H¹(Ω)`. Time
  derivatives are tested against `θ ∈ C_c^∞(0, τ)`.
* A `C²` boundary is given by a `C²` defining function `ρ` with `Ω = {ρ < 0}` and `∇ρ ≠ 0` on
  `{ρ = 0}`; normal derivatives are taken along `∇ρ`.
* Derivative fields (gradients, Hessians, time derivatives) are carried as data and constrained
  by the regularity predicates; weak derivatives are determined almost everywhere.
* Norms are `ℝ≥0∞`-valued lower integrals, `eLpNorm`s, suprema and essential suprema, so an
  infinite norm never collapses to a junk value.
* `F' = deriv F`, `F'' = iteratedDeriv 2 F`; `P' = deriv P`, `h' = deriv h`.

## References

* M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard tumour
  growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204: hypotheses
  A1–A9, B1–B7, C1–C5, Definitions 3.4 and 3.6, Theorems 2.1, 3.10, 4.7, 4.8, 4.11, 5.2, 5.3,
  5.5, 5.7, 5.9, Propositions 4.1, 4.4, 4.5 and Remarks 5.8 and 5.10; equations (1.1)–(1.6),
  (2.3)–(2.5), (4.12)–(4.14), (5.2)–(5.6), (5.23)–(5.30) and (5.34).
-/

open MeasureTheory Set Filter Topology Function
open scoped ENNReal InnerProductSpace RealInnerProductSpace ContDiff

@[expose] public section

namespace Domains.Biology.CancerGenomics.NonlocalCahnHilliardTherapy

local notation "ℝ^" N:max => EuclideanSpace ℝ (Fin N)

variable {N : ℕ}

/-! ### Function spaces on a domain -/

/-- **Smooth compactly supported test function on `ℝᴺ`.** `ψ : ℝᴺ → ℝ` is `C^∞` and has
compact support; no condition is imposed on the boundary of any domain.

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204, Section 2
(test functions of the variational formulation of Theorem 2.1). -/
def IsTestFunction (ψ : (ℝ^N) → ℝ) : Prop :=
  ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ

/-- **Smooth time test function on `(0, τ)`.** `θ : ℝ → ℝ` is `C^∞` with compact support
contained in the open interval `(0, τ)`.

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204, Section 2
(the variational formulation of Theorem 2.1 holds for a.e. `t ∈ (0, T)`). -/
def IsTimeTest (τ : ℝ) (θ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ Ioo 0 τ

/-- **Weak gradient on a set.** `G : ℝᴺ → ℝᴺ` is a weak gradient of `f : ℝᴺ → ℝ` on `U`: `f`
and `G` are locally integrable on `U`, and for every test function `ψ` with `tsupport ψ ⊆ U`
and every direction `v`, `∫_U f ∂ᵥψ = -∫_U ⟪G, v⟫ ψ`, with `∂ᵥψ(x) = Dψ(x) v`.

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204, Section 2
(the Sobolev spaces `W^{k,p}(Ω)`). -/
def IsWeakGradientOn (U : Set (ℝ^N)) (f : (ℝ^N) → ℝ) (G : (ℝ^N) → ℝ^N) : Prop :=
  LocallyIntegrableOn f U ∧ LocallyIntegrableOn G U ∧
    ∀ ψ : (ℝ^N) → ℝ, IsTestFunction ψ → tsupport ψ ⊆ U → ∀ v : ℝ^N,
      ∫ x in U, f x * fderiv ℝ ψ x v = -∫ x in U, ⟪G x, v⟫ * ψ x

/-- **Sobolev space `W^{1,p}(U)` with a given gradient.** `f ∈ Lᵖ(U)`, `G` is a weak gradient of
`f` on `U`, and `G ∈ Lᵖ(U; ℝᴺ)`.

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204, Section 2
(`V = H¹(Ω)` and `W^{1,p}(Ω)`). -/
def IsW1With (p : ℝ≥0∞) (U : Set (ℝ^N)) (f : (ℝ^N) → ℝ) (G : (ℝ^N) → ℝ^N) : Prop :=
  MemLp f p (volume.restrict U) ∧ IsWeakGradientOn U f G ∧ MemLp G p (volume.restrict U)

/-- **Sobolev space `W^{2,p}(U)` with given first and second derivatives.** `f ∈ W^{1,p}(U)`
with weak gradient `G`, and for every direction `v` the component `x ↦ ⟪G x, v⟫` lies in
`W^{1,p}(U)` with weak gradient `x ↦ H x v`; `⟪H x v, w⟫` is the weak derivative `∂_w ∂_v f`.

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204, Section 2
(`H²(Ω)` and `W^{2,p}(Ω)`). -/
def IsW2With (p : ℝ≥0∞) (U : Set (ℝ^N)) (f : (ℝ^N) → ℝ) (G : (ℝ^N) → ℝ^N)
    (H : (ℝ^N) → (ℝ^N) → ℝ^N) : Prop :=
  IsW1With p U f G ∧ ∀ v : ℝ^N, IsW1With p U (fun x => ⟪G x, v⟫) (fun x => H x v)

/-- **Laplacian of a Hessian field.** `Δf(x) = Σᵢ ⟪H x eᵢ, eᵢ⟫` over the standard basis `eᵢ` of
`ℝᴺ`, for a Hessian field `H` as in `IsW2With`.

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204, system
(1.2)–(1.6). -/
noncomputable def laplacian (H : (ℝ^N) → (ℝ^N) → ℝ^N) (x : ℝ^N) : ℝ :=
  ∑ i : Fin N, ⟪H x (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫

/-- **`H²(Ω)` norm with given derivative fields.** `‖f‖_{L²(Ω)} + ‖G‖_{L²(Ω)} +
Σᵢ ‖H · eᵢ‖_{L²(Ω)}`, in `[0, ∞]`.

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204,
Theorem 4.11 (the norms of the initial data). -/
noncomputable def h2Norm (Ω : Set (ℝ^N)) (f : (ℝ^N) → ℝ) (G : (ℝ^N) → ℝ^N)
    (H : (ℝ^N) → (ℝ^N) → ℝ^N) : ℝ≥0∞ :=
  eLpNorm f 2 (volume.restrict Ω) + eLpNorm G 2 (volume.restrict Ω) +
    ∑ i : Fin N, eLpNorm (fun x => H x (EuclideanSpace.single i 1)) 2 (volume.restrict Ω)

/-- **Classical gradients are weak gradients.** If `f : ℝᴺ → ℝ` has Fréchet derivative
`Df(x) = ⟪G x, ·⟫` at every `x` and `G` is continuous, then `G` is a weak gradient of `f` on every
set `U`.

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204, Section 2
(the Sobolev spaces `W^{k,p}(Ω)`). -/
theorem isWeakGradientOn_of_hasFDerivAt {f : (ℝ^N) → ℝ} {G : (ℝ^N) → ℝ^N}
    (hf : ∀ x, HasFDerivAt f (innerSL ℝ (G x)) x) (hG : Continuous G) (U : Set (ℝ^N)) :
    IsWeakGradientOn U f G := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
  refine ⟨hfc.locallyIntegrable.locallyIntegrableOn U, hG.locallyIntegrable.locallyIntegrableOn U,
    ?_⟩
  intro ψ hψ hsupp v
  have hψc : Continuous ψ := hψ.1.continuous
  have hψd : Differentiable ℝ ψ := hψ.1.differentiable (by simp)
  have hdψc : Continuous fun x => fderiv ℝ ψ x v :=
    (hψ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdf : ∀ x, fderiv ℝ f x v = ⟪G x, v⟫ := fun x => by rw [(hf x).fderiv]; rfl
  have hGv : Continuous fun x => ⟪G x, v⟫ := hG.inner continuous_const
  have hcs1 : HasCompactSupport fun x => f x * fderiv ℝ ψ x v :=
    (hψ.2.fderiv_apply (𝕜 := ℝ) v).mul_left
  have hcs2 : HasCompactSupport fun x => ⟪G x, v⟫ * ψ x := hψ.2.mul_left
  have hcs3 : HasCompactSupport fun x => f x * ψ x := hψ.2.mul_left
  have hout : ∀ x, x ∉ U → ψ x = 0 ∧ fderiv ℝ ψ x = 0 := by
    intro x hx
    have hx' : x ∉ tsupport ψ := fun h => hx (hsupp h)
    exact ⟨image_eq_zero_of_notMem_tsupport hx',
      by_contra fun h => hx' (support_fderiv_subset ℝ h)⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [(hout x hx).2],
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [(hout x hx).1]]
  have i2 : Integrable (fun x => ⟪G x, v⟫ * ψ x) (volume : Measure (ℝ^N)) :=
    (hGv.mul hψc).integrable_of_hasCompactSupport hcs2
  have i1 : Integrable (fun x => f x * fderiv ℝ ψ x v) (volume : Measure (ℝ^N)) :=
    (hfc.mul hdψc).integrable_of_hasCompactSupport hcs1
  have i3 : Integrable (fun x => f x * ψ x) (volume : Measure (ℝ^N)) :=
    (hfc.mul hψc).integrable_of_hasCompactSupport hcs3
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := f) (g := ψ)
    (v := v) (by simpa only [hdf] using i2) i1 i3
    (fun x _ => (hf x).differentiableAt) (fun x _ => hψd x)
  simpa only [hdf] using h

/-- **Bounded `C²` domain given by a defining function.** `Ω ⊆ ℝᴺ` is bounded and connected,
`ρ : ℝᴺ → ℝ` is `C²`, `Ω = {x | ρ x < 0}`, and `Dρ(x) ≠ 0` wherever `ρ x = 0`.

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204, Section 2
(open bounded domain with boundary of class `C²`). -/
def IsC2Domain (Ω : Set (ℝ^N)) (ρ : (ℝ^N) → ℝ) : Prop :=
  IsConnected Ω ∧ Bornology.IsBounded Ω ∧ ContDiff ℝ 2 ρ ∧ Ω = {x | ρ x < 0} ∧
    ∀ x, ρ x = 0 → fderiv ℝ ρ x ≠ 0

/-- **Vanishing normal component of a gradient continuous up to the boundary.** `G` agrees a.e.
on `Ω` with a field `Ĝ` continuous on `closure Ω`, and `Dρ(x)(Ĝ x) = 0`, i.e. `⟪Ĝ x, ∇ρ x⟫ = 0`,
at every `x ∈ frontier Ω`.

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204,
Definition 3.4 (the boundary condition `𝓑(x, ψ₀) = 0`). -/
def HasZeroNormalTrace (Ω : Set (ℝ^N)) (ρ : (ℝ^N) → ℝ) (G : (ℝ^N) → ℝ^N) : Prop :=
  ∃ Ĝ : (ℝ^N) → ℝ^N, ContinuousOn Ĝ (closure Ω) ∧ (∀ᵐ x ∂(volume.restrict Ω), Ĝ x = G x) ∧
    ∀ x ∈ frontier Ω, fderiv ℝ ρ x (Ĝ x) = 0

/-- **Vanishing normal derivative in Green form.** For `f ∈ H²(Ω)` with gradient `G` and Hessian
field `H`: for every test function `ζ` on `ℝᴺ`, `x ↦ Δf(x) ζ(x) + ⟪G x, ∇ζ(x)⟫` is integrable on
`Ω` with integral `0`; it is the form in which the conditions `∂ₙf = 0` of (4.12) and C5 are
stated.

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204,
condition (4.12) and hypothesis C5. -/
def HasZeroNormalDerivGreen (Ω : Set (ℝ^N)) (G : (ℝ^N) → ℝ^N) (H : (ℝ^N) → (ℝ^N) → ℝ^N) :
    Prop :=
  ∀ ζ : (ℝ^N) → ℝ, IsTestFunction ζ →
    IntegrableOn (fun x => laplacian H x * ζ x + fderiv ℝ ζ x (G x)) Ω ∧
      ∫ x in Ω, (laplacian H x * ζ x + fderiv ℝ ζ x (G x)) = 0

/-- **Gagliardo integrand of order `s - 1`.** `‖G x - G y‖ᵖ / ‖x - y‖^{N + (s - 1)p}` at
`z = (x, y)`.

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204,
Section 3.1 (the fractional spaces `W^{s,p}(Ω)`, `1 < s < 2`). -/
noncomputable def gagliardo (N : ℕ) (s p : ℝ) (G : (ℝ^N) → ℝ^N) (z : (ℝ^N) × ℝ^N) : ℝ :=
  ‖G z.1 - G z.2‖ ^ p / ‖z.1 - z.2‖ ^ ((N : ℝ) + (s - 1) * p)

/-- **Sobolev–Slobodeckij space `W^{s,p}(Ω)`, `1 < s < 2`, with a given gradient.** `f ∈
W^{1,p}(Ω)` with weak gradient `G`, and the Gagliardo integrand of `G` of order `s - 1` is
integrable on `Ω × Ω`.

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204,
Section 3.1 and Definition 3.4. -/
def IsWspWith (s p : ℝ) (Ω : Set (ℝ^N)) (f : (ℝ^N) → ℝ) (G : (ℝ^N) → ℝ^N) : Prop :=
  IsW1With (ENNReal.ofReal p) Ω f G ∧ IntegrableOn (gagliardo N s p G) (Ω ×ˢ Ω)

/-- **Sobolev–Slobodeckij norm.** For `f` with weak gradient `G` and `1 < s < 2`,
`‖f‖_{W^{s,p}(Ω)} = (∫_Ω |f|ᵖ + ∫_Ω ‖G‖ᵖ + ∫∫_{Ω×Ω} ‖G x - G y‖ᵖ / ‖x - y‖^{N+(s-1)p})^{1/p}`,
with lower integrals, valued in `[0, ∞]`.

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204,
Theorem 3.10 (the norm of `(W^{s,p}(Ω))²` in the blow-up alternative). -/
noncomputable def wspNorm (s p : ℝ) (Ω : Set (ℝ^N)) (f : (ℝ^N) → ℝ) (G : (ℝ^N) → ℝ^N) :
    ℝ≥0∞ :=
  ((∫⁻ x in Ω, ENNReal.ofReal (|f x| ^ p)) + (∫⁻ x in Ω, ENNReal.ofReal (‖G x‖ ^ p)) +
      ∫⁻ z in Ω ×ˢ Ω, ENNReal.ofReal (gagliardo N s p G z)) ^ (1 / p)

/-! ### The model and its hypotheses -/

/-- **Non-local Cahn–Hilliard tumour model.** The domain `Ω ⊆ ℝᴺ`, the final time `T`, the
coefficients `A`, `B`, the chemotaxis coefficient `χ`, the interaction kernel `J`, the potential
`F`, the proliferation function `P` and the therapy weight `h` of the system in the module
docstring.

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204,
system (1.2)–(1.6) and Section 2. -/
structure Model (N : ℕ) where
  /-- the spatial domain -/
  Ω : Set (ℝ^N)
  /-- the final time -/
  T : ℝ
  /-- the coefficient of `F'(φ)` -/
  A : ℝ
  /-- the coefficient of the non-local terms -/
  B : ℝ
  /-- the chemotaxis coefficient -/
  χ : ℝ
  /-- the interaction kernel -/
  J : (ℝ^N) → ℝ
  /-- the double-well potential -/
  F : ℝ → ℝ
  /-- the proliferation function -/
  P : ℝ → ℝ
  /-- the therapy weight multiplying the control `u` -/
  h : ℝ → ℝ

namespace Model

variable (M : Model N)

/-- **Non-local convolution over the domain.** `(J ∗ f)(x) = ∫_Ω J(x - y) f(y) dy`.

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204,
equation (1.3) and hypothesis A2. -/
noncomputable def convolve (f : (ℝ^N) → ℝ) (x : ℝ^N) : ℝ :=
  ∫ y in M.Ω, M.J (x - y) * f y

/-- **Kernel mass.** `a(x) = (J ∗ 1)(x) = ∫_Ω J(x - y) dy`.

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204,
hypothesis A2. -/
noncomputable def kernelMass (x : ℝ^N) : ℝ :=
  ∫ y in M.Ω, M.J (x - y)

/-- **Chemical potential.** `μ = A F'(φ) + B a φ - B J ∗ φ - χ σ`.

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204,
equation (1.3). -/
noncomputable def chemicalPotential (φ σ : (ℝ^N) → ℝ) (x : ℝ^N) : ℝ :=
  M.A * deriv M.F (φ x) + M.B * M.kernelMass x * φ x - M.B * M.convolve φ x - M.χ * σ x

/-- **Proliferation flux.** `P(φ)(σ + χ(1 - φ) - μ)` at the values `φ, σ, μ`.

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204,
equations (1.2) and (1.4). -/
def flux (φ σ μ : ℝ) : ℝ :=
  M.P φ * (σ + M.χ * (1 - φ) - μ)

/-- **Hypothesis A1.** `A > 0`, `B > 0` and `χ ≥ 0`.

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204, A1. -/
def A1 : Prop := 0 < M.A ∧ 0 < M.B ∧ 0 ≤ M.χ

/-- **Hypothesis A2 (interaction kernel).** `J` has a weak gradient `DJ` on `ℝᴺ` (so `J ∈
W^{1,1}_loc(ℝᴺ)`); `b* = sup_{x∈Ω} ∫_Ω ‖DJ(x - y)‖ dy < ∞`; `J(-z) = J(z)`; `a = J ∗ 1 ≥ 0`
a.e. on `Ω`; and `a* = sup_{x∈Ω} ∫_Ω |J(x - y)| dy < ∞`; the two suprema are over integrals of
functions `y ↦ DJ(x - y)`, `y ↦ J(x - y)` integrable on `Ω`.

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204, A2. -/
def A2 : Prop :=
  (∃ DJ : (ℝ^N) → ℝ^N, IsWeakGradientOn univ M.J DJ ∧
      ∃ b : ℝ, ∀ x ∈ M.Ω, IntegrableOn (fun y => DJ (x - y)) M.Ω ∧
        ∫ y in M.Ω, ‖DJ (x - y)‖ ≤ b) ∧
    (∀ z, M.J (-z) = M.J z) ∧ (∀ᵐ x ∂(volume.restrict M.Ω), 0 ≤ M.kernelMass x) ∧
    ∃ a : ℝ, ∀ x ∈ M.Ω, IntegrableOn (fun y => M.J (x - y)) M.Ω ∧
      ∫ y in M.Ω, |M.J (x - y)| ≤ a

/-- **Hypothesis A3.** `F ∈ C²(ℝ)` and some `c₀ > χ²` has `A F''(s) + B a(x) ≥ c₀` for a.e.
`x ∈ Ω` and all `s ∈ ℝ`.

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204, A3. -/
def A3 : Prop :=
  ContDiff ℝ 2 M.F ∧ ∃ c₀ : ℝ, M.χ ^ 2 < c₀ ∧
    ∀ᵐ x ∂(volume.restrict M.Ω), ∀ s : ℝ, c₀ ≤ M.A * iteratedDeriv 2 M.F s + M.B * M.kernelMass x

/-- **Hypothesis A4.** `F(s) ≥ c₂ |s|² - c₁` for all `s`, for some `c₁` and some `c₂ > χ²/A`.

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204, A4. -/
def A4 : Prop :=
  ∃ c₁ c₂ : ℝ, M.χ ^ 2 / M.A < c₂ ∧ ∀ s : ℝ, c₂ * |s| ^ 2 - c₁ ≤ M.F s

/-- **Hypothesis A5.** `|F'(s)|^z ≤ c₃ F(s) + c₄` for all `s`, for some `z ∈ (1, 2]`, `c₃ > 0`
and `c₄ ≥ 0` (real power `z`).

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204, A5. -/
def A5 : Prop :=
  ∃ z c₃ c₄ : ℝ, 1 < z ∧ z ≤ 2 ∧ 0 < c₃ ∧ 0 ≤ c₄ ∧
    ∀ s : ℝ, |deriv M.F s| ^ z ≤ c₃ * M.F s + c₄

/-- **Hypothesis A6.** `P` is continuous and `0 ≤ P(s) ≤ c₅(1 + |s|^q)` for all `s`, for some
`c₅ > 0` and `q ∈ [1, 4/3]`.

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204, A6. -/
def A6 : Prop :=
  Continuous M.P ∧ ∃ c₅ q : ℝ, 0 < c₅ ∧ 1 ≤ q ∧ q ≤ 4 / 3 ∧
    ∀ s : ℝ, 0 ≤ M.P s ∧ M.P s ≤ c₅ * (1 + |s| ^ q)

/-- **Hypothesis A7.** `h` is continuous and bounded.

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204, A7. -/
def A7 : Prop := Continuous M.h ∧ ∃ C : ℝ, ∀ s : ℝ, |M.h s| ≤ C

/-- **Standing hypotheses A1–A7.** The conjunction `A1 ∧ A2 ∧ A3 ∧ A4 ∧ A5 ∧ A6 ∧ A7`.

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204,
A1–A7. -/
def StandingHypotheses : Prop :=
  M.A1 ∧ M.A2 ∧ M.A3 ∧ M.A4 ∧ M.A5 ∧ M.A6 ∧ M.A7

/-- **Kernel of class `W^{2,1}_loc(ℝᴺ)`.** `J` has a weak gradient `DJ` on `ℝᴺ` and each
component `x ↦ ⟪DJ x, v⟫` has a weak gradient `x ↦ HJ x v` on `ℝᴺ` (local integrability is
part of `IsWeakGradientOn`).

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204, B1. -/
def IsLocW21 (J : (ℝ^N) → ℝ) : Prop :=
  ∃ (DJ : (ℝ^N) → ℝ^N) (HJ : (ℝ^N) → (ℝ^N) → ℝ^N), IsWeakGradientOn univ J DJ ∧
    ∀ v : ℝ^N, IsWeakGradientOn univ (fun x => ⟪DJ x, v⟫) (fun x => HJ x v)

/-- **Admissible kernel.** `J ∈ W^{1,1}_loc(ℝᴺ)`, `J` is `C³` on `ℝᴺ \ {0}`, `J(x) = J₀(‖x‖)` for
`x ≠ 0` with `J₀` non-increasing on `(0, ∞)`, for some `R₀ > 0` both `r ↦ J₀''(r)` and
`r ↦ J₀'(r)/r` are monotone (non-decreasing or non-increasing) on `(0, R₀)`, and
`‖D³J(x)‖ ≤ C ‖x‖^{-N-1}` for `x ≠ 0`, for some `C > 0`.

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204,
Definition 3.6. -/
def IsAdmissibleKernel (J : (ℝ^N) → ℝ) : Prop :=
  (∃ DJ : (ℝ^N) → ℝ^N, IsWeakGradientOn univ J DJ) ∧ ContDiffOn ℝ 3 J {0}ᶜ ∧
    ∃ J₀ : ℝ → ℝ, AntitoneOn J₀ (Ioi 0) ∧ (∀ x : ℝ^N, x ≠ 0 → J x = J₀ ‖x‖) ∧
      (∃ R₀ : ℝ, 0 < R₀ ∧
        (MonotoneOn (deriv (deriv J₀)) (Ioo 0 R₀) ∨ AntitoneOn (deriv (deriv J₀)) (Ioo 0 R₀)) ∧
        (MonotoneOn (fun r => deriv J₀ r / r) (Ioo 0 R₀) ∨
          AntitoneOn (fun r => deriv J₀ r / r) (Ioo 0 R₀))) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ^N, x ≠ 0 → ‖iteratedFDeriv ℝ 3 J x‖ ≤ C * ‖x‖ ^ (-((N : ℝ) + 1))

/-- **Hypothesis B1.** `J ∈ W^{2,1}_loc(ℝᴺ)` (`IsLocW21`) or `J` is admissible
(`IsAdmissibleKernel`).

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204, B1. -/
def B1 : Prop := IsLocW21 M.J ∨ IsAdmissibleKernel M.J

/-- **Hypothesis B2.** `F ∈ C⁴(ℝ)`.

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204, B2. -/
def B2 : Prop := ContDiff ℝ 4 M.F

/-- **Hypotheses B3 and B4.** `P ∈ C¹(ℝ)` and `h ∈ C¹(ℝ)`.

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204, B3
and B4. -/
def B34 : Prop := ContDiff ℝ 1 M.P ∧ ContDiff ℝ 1 M.h

/-- **Hypothesis B7.** `P` is bounded.

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204, B7. -/
def B7 : Prop := ∃ C : ℝ, ∀ s : ℝ, |M.P s| ≤ C

/-- **Hypothesis C4.** `P, h ∈ C²(ℝ)` and both are bounded.

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204, C4. -/
def C4 : Prop :=
  ContDiff ℝ 2 M.P ∧ ContDiff ℝ 2 M.h ∧ (∃ C : ℝ, ∀ s : ℝ, |M.P s| ≤ C) ∧
    ∃ C : ℝ, ∀ s : ℝ, |M.h s| ≤ C

end Model

/-! ### Space-time regularity classes -/

/-- **Space-time cylinder measure.** Lebesgue measure on `Q_τ = (0, τ) × Ω`, the product of
Lebesgue measure on `(0, τ)` and on `Ω`.

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204, Section 2
(`Q_t = Ω × (0, t)`). -/
noncomputable def cylinder (Ω : Set (ℝ^N)) (τ : ℝ) : Measure (ℝ × ℝ^N) :=
  (volume.restrict (Ioo 0 τ)).prod (volume.restrict Ω)

/-- **Time-weighted cylinder measure.** The product of `t^{p(1-ρ)} dt` on `(0, τ)` and Lebesgue
measure on `Ω`, so that `∫ |f|ᵖ` against it is `∫_0^τ t^{p(1-ρ)} ∫_Ω |f(t, x)|ᵖ dx dt`.

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204,
Section 3.1 (the spaces `Lᵖ_ρ(0, T; X)`). -/
noncomputable def weightedCylinder (Ω : Set (ℝ^N)) (p ρ τ : ℝ) : Measure (ℝ × ℝ^N) :=
  ((volume.restrict (Ioo 0 τ)).withDensity fun t => ENNReal.ofReal (t ^ (p * (1 - ρ)))).prod
    (volume.restrict Ω)

/-- **Space-time field with derivative fields.** A field `val(t, x)` with a time derivative
field `dt`, a spatial gradient field `grad` and a spatial Hessian field `hess`, where
`hess t x v` stands for the gradient of `x ↦ ⟪grad t x, v⟫`; the regularity predicates
(`IsStrongClass`, `IsMaxRegClass`) state the conditions these fields satisfy.

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204,
Sections 3 and 4 (the derivatives `∂ₜφ`, `∇φ`, `∇²φ` of maximal and strong solutions). -/
structure SpaceTimeField (N : ℕ) where
  /-- the field -/
  val : ℝ → (ℝ^N) → ℝ
  /-- its time derivative field -/
  dt : ℝ → (ℝ^N) → ℝ
  /-- its spatial gradient field -/
  grad : ℝ → (ℝ^N) → ℝ^N
  /-- its spatial Hessian field -/
  hess : ℝ → (ℝ^N) → (ℝ^N) → ℝ^N

/-- **Difference of space-time fields.** `(f - g)` componentwise in the field and all three
derivative fields.

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204,
Theorems 4.11 and 5.5 (differences of solutions). -/
def SpaceTimeField.sub (f g : SpaceTimeField N) : SpaceTimeField N :=
  ⟨f.val - g.val, f.dt - g.dt, f.grad - g.grad, f.hess - g.hess⟩

/-- **Weak time derivative on a cylinder.** For every time test function `θ` on `(0, τ)` and
every test function `ζ` with `tsupport ζ ⊆ Ω`, `f ζ θ'` and `g ζ θ` are integrable on `Q_τ` and
`∫_{Q_τ} f ζ θ' = -∫_{Q_τ} g ζ θ`.

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204,
Sections 3.1 and 4 (the spaces `W^{1,p}(0, T; Lᵖ(Ω))`). -/
def IsWeakTimeDeriv (Ω : Set (ℝ^N)) (τ : ℝ) (f g : ℝ → (ℝ^N) → ℝ) : Prop :=
  ∀ θ : ℝ → ℝ, IsTimeTest τ θ → ∀ ζ : (ℝ^N) → ℝ, IsTestFunction ζ → tsupport ζ ⊆ Ω →
    Integrable (fun z : ℝ × ℝ^N => f z.1 z.2 * ζ z.2 * deriv θ z.1) (cylinder Ω τ) ∧
      Integrable (fun z : ℝ × ℝ^N => g z.1 z.2 * ζ z.2 * θ z.1) (cylinder Ω τ) ∧
      ∫ z, f z.1 z.2 * ζ z.2 * deriv θ z.1 ∂(cylinder Ω τ) =
        -∫ z, g z.1 z.2 * ζ z.2 * θ z.1 ∂(cylinder Ω τ)

/-- **Strong regularity class `W^{1,p}(0,τ; Lᵖ(Ω)) ∩ C⁰([0,τ]; W^{1,p}(Ω)) ∩ Lᵖ(0,τ; W^{2,p}(Ω))
∩ C⁰([0,τ] × Ω̄)`.** `f.dt` is the weak time derivative of `f.val`; `f.val`, `f.dt`, `f.grad`
and every Hessian component `f.hess · · v` lie in `Lᵖ(Q_τ)`; for a.e. `t`, `f.val t ∈ W^{2,p}(Ω)`
with fields `f.grad t`, `f.hess t`; for every `t ∈ [0, τ]`, `f.val t ∈ W^{1,p}(Ω)` with gradient
`f.grad t`, and `t ↦ (f.val t, f.grad t)` is continuous on `[0, τ]` in `Lᵖ(Ω)`; and `f.val` agrees
on each slice `t ∈ [0, τ]` a.e. with a function continuous on `[0, τ] × Ω̄`.

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204,
Theorem 4.8 (with `p = 6`). -/
def IsStrongClass (Ω : Set (ℝ^N)) (τ : ℝ) (p : ℝ≥0∞) (f : SpaceTimeField N) : Prop :=
  IsWeakTimeDeriv Ω τ f.val f.dt ∧ MemLp (uncurry f.val) p (cylinder Ω τ) ∧
    MemLp (uncurry f.dt) p (cylinder Ω τ) ∧ MemLp (uncurry f.grad) p (cylinder Ω τ) ∧
    (∀ v : ℝ^N, MemLp (fun z : ℝ × ℝ^N => f.hess z.1 z.2 v) p (cylinder Ω τ)) ∧
    (∀ᵐ t ∂(volume.restrict (Ioo 0 τ)), IsW2With p Ω (f.val t) (f.grad t) (f.hess t)) ∧
    (∀ t ∈ Icc 0 τ, IsW1With p Ω (f.val t) (f.grad t)) ∧
    (∀ t ∈ Icc 0 τ, Tendsto (fun s => eLpNorm (f.val s - f.val t) p (volume.restrict Ω) +
      eLpNorm (f.grad s - f.grad t) p (volume.restrict Ω)) (𝓝[Icc 0 τ] t) (𝓝 0)) ∧
    ∃ g : ℝ → (ℝ^N) → ℝ, ContinuousOn (uncurry g) (Icc 0 τ ×ˢ closure Ω) ∧
      ∀ t ∈ Icc 0 τ, f.val t =ᵐ[volume.restrict Ω] g t

/-- **Strong norm.** `‖f‖_{Lᵖ(Q_τ)} + ‖∂ₜf‖_{Lᵖ(Q_τ)} + sup_{t∈[0,τ]} (‖f(t)‖_{Lᵖ(Ω)} +
‖∇f(t)‖_{Lᵖ(Ω)}) + ‖∇f‖_{Lᵖ(Q_τ)} + Σᵢ ‖∇²f eᵢ‖_{Lᵖ(Q_τ)}`, the norm of the strong class.

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204,
estimate (4.13). -/
noncomputable def strongNorm (Ω : Set (ℝ^N)) (τ : ℝ) (p : ℝ≥0∞) (f : SpaceTimeField N) :
    ℝ≥0∞ :=
  eLpNorm (uncurry f.val) p (cylinder Ω τ) + eLpNorm (uncurry f.dt) p (cylinder Ω τ) +
    (⨆ t ∈ Icc 0 τ, eLpNorm (f.val t) p (volume.restrict Ω) +
      eLpNorm (f.grad t) p (volume.restrict Ω)) +
    eLpNorm (uncurry f.grad) p (cylinder Ω τ) +
    ∑ i : Fin N, eLpNorm (fun z : ℝ × ℝ^N => f.hess z.1 z.2 (EuclideanSpace.single i 1)) p
      (cylinder Ω τ)

/-- **Norm of `H¹(0,τ; L²(Ω)) ∩ L^∞(0,τ; H¹(Ω)) ∩ L²(0,τ; H²(Ω))`.** `‖f‖_{L²(Q_τ)} +
‖∂ₜf‖_{L²(Q_τ)} + ess sup_{t∈(0,τ)} (‖f(t)‖_{L²(Ω)} + ‖∇f(t)‖_{L²(Ω)}) + ‖∇f‖_{L²(Q_τ)} +
Σᵢ ‖∇²f eᵢ‖_{L²(Q_τ)}`.

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204,
Theorem 4.11 (the norms on the left of (4.14)). -/
noncomputable def yNorm (Ω : Set (ℝ^N)) (τ : ℝ) (f : SpaceTimeField N) : ℝ≥0∞ :=
  eLpNorm (uncurry f.val) 2 (cylinder Ω τ) + eLpNorm (uncurry f.dt) 2 (cylinder Ω τ) +
    essSup (fun t => eLpNorm (f.val t) 2 (volume.restrict Ω) +
      eLpNorm (f.grad t) 2 (volume.restrict Ω)) (volume.restrict (Ioo 0 τ)) +
    eLpNorm (uncurry f.grad) 2 (cylinder Ω τ) +
    ∑ i : Fin N, eLpNorm (fun z : ℝ × ℝ^N => f.hess z.1 z.2 (EuclideanSpace.single i 1)) 2
      (cylinder Ω τ)

/-- **Space-time `L²(0,τ; H¹(Ω))` norm of a test function.** `‖ψ‖_{L²(Q_τ)} + ‖∇ₓψ‖_{L²(Q_τ)}`,
where `‖∇ₓψ(t, x)‖` is the operator norm of `w ↦ Dψ(t, x)(0, w)`.

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204,
Theorem 2.1 (the space `L²(0, T; V)`). -/
noncomputable def testNormL2H1 (Ω : Set (ℝ^N)) (τ : ℝ) (ψ : ℝ × (ℝ^N) → ℝ) : ℝ≥0∞ :=
  eLpNorm ψ 2 (cylinder Ω τ) +
    eLpNorm (fun z => ‖(fderiv ℝ ψ z).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ^N))‖) 2
      (cylinder Ω τ)

/-- **Dual norm of a time derivative, `‖∂ₜf‖_{L²(0,τ; H¹(Ω)*)}`.** The supremum, over smooth
`ψ : ℝ × ℝᴺ → ℝ` with compact support in `(0, τ) × ℝᴺ`, of
`|∫_{Q_τ} f ∂ₜψ| / ‖ψ‖_{L²(0,τ; H¹(Ω))}` (`testNormL2H1`), in `[0, ∞]`.

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204,
Theorem 2.1 (the space `H¹(0, T; V*)`). -/
noncomputable def timeDerivDualNorm (Ω : Set (ℝ^N)) (τ : ℝ) (f : ℝ → (ℝ^N) → ℝ) : ℝ≥0∞ :=
  ⨆ (ψ : ℝ × (ℝ^N) → ℝ) (_ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ Ioo 0 τ ×ˢ univ),
    ENNReal.ofReal |∫ z, f z.1 z.2 * fderiv ℝ ψ z (1, 0) ∂(cylinder Ω τ)| / testNormL2H1 Ω τ ψ

/-- **Weak class `H¹(0,τ; H¹(Ω)*) ∩ C⁰([0,τ]; L²(Ω)) ∩ L²(0,τ; H¹(Ω))`.** `f, Df ∈ L²(Q_τ)`;
`Df t` is a weak gradient of `f t` on `Ω` for a.e. `t ∈ (0, τ)`; `f t ∈ L²(Ω)` for every
`t ∈ [0, τ]` and `t ↦ f t` is continuous on `[0, τ]` into `L²(Ω)`; and
`timeDerivDualNorm Ω τ f < ⊤`.

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204,
Theorems 2.1, 5.3 and 5.7. -/
def IsWeakClass (Ω : Set (ℝ^N)) (τ : ℝ) (f : ℝ → (ℝ^N) → ℝ) (Df : ℝ → (ℝ^N) → ℝ^N) : Prop :=
  MemLp (uncurry f) 2 (cylinder Ω τ) ∧ MemLp (uncurry Df) 2 (cylinder Ω τ) ∧
    (∀ᵐ t ∂(volume.restrict (Ioo 0 τ)), IsWeakGradientOn Ω (f t) (Df t)) ∧
    (∀ t ∈ Icc 0 τ, MemLp (f t) 2 (volume.restrict Ω)) ∧
    (∀ t ∈ Icc 0 τ,
      Tendsto (fun s => eLpNorm (f s - f t) 2 (volume.restrict Ω)) (𝓝[Icc 0 τ] t) (𝓝 0)) ∧
    timeDerivDualNorm Ω τ f < ⊤

/-- **Class `L^∞(0,τ; L²(Ω)) ∩ L²(0,τ; H¹(Ω))`.** `f, Df ∈ L²(Q_τ)`, `Df t` is a weak gradient
of `f t` on `Ω` for a.e. `t ∈ (0, τ)`, and `ess sup_{t∈(0,τ)} ‖f t‖_{L²(Ω)} < ∞`.

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204,
Theorem 5.3 (the regularity of `η`). -/
def IsLinftyL2Class (Ω : Set (ℝ^N)) (τ : ℝ) (f : ℝ → (ℝ^N) → ℝ) (Df : ℝ → (ℝ^N) → ℝ^N) :
    Prop :=
  MemLp (uncurry f) 2 (cylinder Ω τ) ∧ MemLp (uncurry Df) 2 (cylinder Ω τ) ∧
    (∀ᵐ t ∂(volume.restrict (Ioo 0 τ)), IsWeakGradientOn Ω (f t) (Df t)) ∧
    essSup (fun t => eLpNorm (f t) 2 (volume.restrict Ω)) (volume.restrict (Ioo 0 τ)) < ⊤

/-- **Weak-class norm.** `‖∂ₜf‖_{L²(0,τ; H¹(Ω)*)} + sup_{t∈[0,τ]} ‖f t‖_{L²(Ω)} + ‖f‖_{L²(Q_τ)} +
‖Df‖_{L²(Q_τ)}`.

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204,
Section 5.2 (the norm of the first and third factors of `𝕎`). -/
noncomputable def weakNorm (Ω : Set (ℝ^N)) (τ : ℝ) (f : ℝ → (ℝ^N) → ℝ)
    (Df : ℝ → (ℝ^N) → ℝ^N) : ℝ≥0∞ :=
  timeDerivDualNorm Ω τ f + (⨆ t ∈ Icc 0 τ, eLpNorm (f t) 2 (volume.restrict Ω)) +
    eLpNorm (uncurry f) 2 (cylinder Ω τ) + eLpNorm (uncurry Df) 2 (cylinder Ω τ)

/-- **`L^∞(0,τ; L²(Ω)) ∩ L²(0,τ; H¹(Ω))` norm.** `ess sup_{t∈(0,τ)} ‖f t‖_{L²(Ω)} +
‖f‖_{L²(Q_τ)} + ‖Df‖_{L²(Q_τ)}`.

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204,
Section 5.2 (the norm of the second factor of `𝕎`). -/
noncomputable def linftyL2Norm (Ω : Set (ℝ^N)) (τ : ℝ) (f : ℝ → (ℝ^N) → ℝ)
    (Df : ℝ → (ℝ^N) → ℝ^N) : ℝ≥0∞ :=
  essSup (fun t => eLpNorm (f t) 2 (volume.restrict Ω)) (volume.restrict (Ioo 0 τ)) +
    eLpNorm (uncurry f) 2 (cylinder Ω τ) + eLpNorm (uncurry Df) 2 (cylinder Ω τ)

/-- **Weighted maximal-regularity class `E_{2,ρ}(0,τ) = W^{1,p}_ρ(0,τ; Lᵖ(Ω)) ∩
Lᵖ_ρ(0,τ; W^{2,p}(Ω))`.** `f.dt` is the weak time derivative of `f.val` on `Q_τ`; for a.e.
`t ∈ (0, τ)`, `f.val t ∈ W^{2,p}(Ω)` with fields `f.grad t`, `f.hess t`; and `f.val`, `f.dt`,
`f.grad` and every Hessian component lie in `Lᵖ` of `weightedCylinder Ω p ρ τ`.

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204,
Section 3.1 (the class `E_{2,ρ}`). -/
def IsMaxRegClass (Ω : Set (ℝ^N)) (p ρ τ : ℝ) (f : SpaceTimeField N) : Prop :=
  IsWeakTimeDeriv Ω τ f.val f.dt ∧
    (∀ᵐ t ∂(volume.restrict (Ioo 0 τ)),
      IsW2With (ENNReal.ofReal p) Ω (f.val t) (f.grad t) (f.hess t)) ∧
    MemLp (uncurry f.val) (ENNReal.ofReal p) (weightedCylinder Ω p ρ τ) ∧
    MemLp (uncurry f.dt) (ENNReal.ofReal p) (weightedCylinder Ω p ρ τ) ∧
    MemLp (uncurry f.grad) (ENNReal.ofReal p) (weightedCylinder Ω p ρ τ) ∧
    ∀ v : ℝ^N,
      MemLp (fun z : ℝ × ℝ^N => f.hess z.1 z.2 v) (ENNReal.ofReal p) (weightedCylinder Ω p ρ τ)

/-! ### Solutions of the state, linearised and adjoint systems -/

namespace Model

variable (M : Model N)

/-- **Variational solution of the state system on `(0, τ)`.** For controls `u, v` and initial
data `φ₀, σ₀`, the fields `φ, μ, σ` with spatial gradient fields `Dφ, Dμ, Dσ` satisfy:
* for a.e. `t ∈ (0, τ)`, `Dφ t`, `Dμ t`, `Dσ t` are weak gradients on `Ω` of `φ t`, `μ t`, `σ t`;
* `μ = A F'(φ) + B a φ - B J ∗ φ - χ σ` a.e. on `Q_τ` (`chemicalPotential`);
* for every time test function `θ` on `(0, τ)` and every test function `ζ` on `ℝᴺ`, with
  `R = P(φ)(σ + χ(1 - φ) - μ)` (`flux`), the integrands are integrable on `Q_τ` and
  `∫_{Q_τ} (-φ ζ θ' + (⟪∇μ, ∇ζ⟫ - (R - h(φ) u) ζ) θ) = 0`,
  `∫_{Q_τ} (-σ ζ θ' + (⟪∇σ - χ ∇φ, ∇ζ⟫ - (-R + v) ζ) θ) = 0`;
* `‖φ(t) - φ₀‖_{L²(Ω)} → 0` and `‖σ(t) - σ₀‖_{L²(Ω)} → 0` as `t → 0⁺`.

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204,
Theorem 2.1, formulation (2.3)–(2.5). -/
def IsStateSolution (τ : ℝ) (u v : ℝ → (ℝ^N) → ℝ) (φ₀ σ₀ : (ℝ^N) → ℝ)
    (φ μ σ : ℝ → (ℝ^N) → ℝ) (Dφ Dμ Dσ : ℝ → (ℝ^N) → ℝ^N) : Prop :=
  (∀ᵐ t ∂(volume.restrict (Ioo 0 τ)), IsWeakGradientOn M.Ω (φ t) (Dφ t) ∧
      IsWeakGradientOn M.Ω (μ t) (Dμ t) ∧ IsWeakGradientOn M.Ω (σ t) (Dσ t)) ∧
    (∀ᵐ z ∂(cylinder M.Ω τ), μ z.1 z.2 = M.chemicalPotential (φ z.1) (σ z.1) z.2) ∧
    (∀ θ : ℝ → ℝ, IsTimeTest τ θ → ∀ ζ : (ℝ^N) → ℝ, IsTestFunction ζ →
      Integrable (fun z : ℝ × ℝ^N => -(φ z.1 z.2 * ζ z.2 * deriv θ z.1) +
        (fderiv ℝ ζ z.2 (Dμ z.1 z.2) - (M.flux (φ z.1 z.2) (σ z.1 z.2) (μ z.1 z.2) -
          M.h (φ z.1 z.2) * u z.1 z.2) * ζ z.2) * θ z.1) (cylinder M.Ω τ) ∧
      ∫ z, (-(φ z.1 z.2 * ζ z.2 * deriv θ z.1) +
        (fderiv ℝ ζ z.2 (Dμ z.1 z.2) - (M.flux (φ z.1 z.2) (σ z.1 z.2) (μ z.1 z.2) -
          M.h (φ z.1 z.2) * u z.1 z.2) * ζ z.2) * θ z.1) ∂(cylinder M.Ω τ) = 0 ∧
      Integrable (fun z : ℝ × ℝ^N => -(σ z.1 z.2 * ζ z.2 * deriv θ z.1) +
        (fderiv ℝ ζ z.2 (Dσ z.1 z.2 - M.χ • Dφ z.1 z.2) -
          (-M.flux (φ z.1 z.2) (σ z.1 z.2) (μ z.1 z.2) + v z.1 z.2) * ζ z.2) * θ z.1)
        (cylinder M.Ω τ) ∧
      ∫ z, (-(σ z.1 z.2 * ζ z.2 * deriv θ z.1) +
        (fderiv ℝ ζ z.2 (Dσ z.1 z.2 - M.χ • Dφ z.1 z.2) -
          (-M.flux (φ z.1 z.2) (σ z.1 z.2) (μ z.1 z.2) + v z.1 z.2) * ζ z.2) * θ z.1)
        ∂(cylinder M.Ω τ) = 0) ∧
    Tendsto (fun t => eLpNorm (φ t - φ₀) 2 (volume.restrict M.Ω)) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun t => eLpNorm (σ t - σ₀) 2 (volume.restrict M.Ω)) (𝓝[>] 0) (𝓝 0)

/-- **Weak solution on `(0, T)`.** A variational solution of the state system on `(0, T)`
(`IsStateSolution`) with `φ, σ` in the weak class `H¹(0,T; H¹(Ω)*) ∩ C⁰([0,T]; L²(Ω)) ∩
L²(0,T; H¹(Ω))` and `μ ∈ L²(0,T; H¹(Ω))` (`μ, Dμ ∈ L²(Q_T)`).

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204,
Theorem 2.1. -/
def IsWeakSolution (u v : ℝ → (ℝ^N) → ℝ) (φ₀ σ₀ : (ℝ^N) → ℝ) (φ μ σ : ℝ → (ℝ^N) → ℝ)
    (Dφ Dμ Dσ : ℝ → (ℝ^N) → ℝ^N) : Prop :=
  M.IsStateSolution M.T u v φ₀ σ₀ φ μ σ Dφ Dμ Dσ ∧ IsWeakClass M.Ω M.T φ Dφ ∧
    MemLp (uncurry μ) 2 (cylinder M.Ω M.T) ∧ MemLp (uncurry Dμ) 2 (cylinder M.Ω M.T) ∧
    IsWeakClass M.Ω M.T σ Dσ

/-- **Strong solution on `(0, T)`.** A variational solution of the state system on `(0, T)`
whose three components lie in the strong class with `p = 6` (`IsStrongClass`), the gradients
of the variational formulation being the fields' `grad`.

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204,
Theorem 4.8. -/
def IsStrongSolution (u v : ℝ → (ℝ^N) → ℝ) (φ₀ σ₀ : (ℝ^N) → ℝ) (φ μ σ : SpaceTimeField N) :
    Prop :=
  M.IsStateSolution M.T u v φ₀ σ₀ φ.val μ.val σ.val φ.grad μ.grad σ.grad ∧
    IsStrongClass M.Ω M.T 6 φ ∧ IsStrongClass M.Ω M.T 6 μ ∧ IsStrongClass M.Ω M.T 6 σ

/-- **Compatible initial data in `M^{s,p}`.** `φ₀, σ₀ ∈ W^{s,p}(Ω)` with gradients `Gφ, Gσ`
(`IsWspWith`), the potential `μ₀ = A F'(φ₀) + B a φ₀ - B J ∗ φ₀ - χ σ₀` has a weak gradient on
`Ω` whose normal component vanishes on `∂Ω` (`HasZeroNormalTrace`), and the normal component
of `Gσ - χ Gφ` vanishes on `∂Ω`; these are the conditions `∂ₙμ₀ = ∂ₙ(σ₀ - χφ₀) = 0` of
Definition 3.4.

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204,
Definition 3.4. -/
def IsCompatibleWsp (ρΩ : (ℝ^N) → ℝ) (s p : ℝ) (φ₀ σ₀ : (ℝ^N) → ℝ) (Gφ Gσ : (ℝ^N) → ℝ^N) :
    Prop :=
  IsWspWith s p M.Ω φ₀ Gφ ∧ IsWspWith s p M.Ω σ₀ Gσ ∧
    (∃ Gμ : (ℝ^N) → ℝ^N, IsWeakGradientOn M.Ω (M.chemicalPotential φ₀ σ₀) Gμ ∧
      HasZeroNormalTrace M.Ω ρΩ Gμ) ∧
    HasZeroNormalTrace M.Ω ρΩ (Gσ - M.χ • Gφ)

/-- **Compatible `H²` initial data.** `φ₀, σ₀ ∈ H²(Ω)` with fields `(Gφ, Hφ)`, `(Gσ, Hσ)`; the
potential `μ₀ = A F'(φ₀) + B a φ₀ - B J ∗ φ₀ - χ σ₀` lies in `H²(Ω)` with some fields
`(Gμ, Hμ)`; and `∂ₙμ₀ = ∂ₙσ₀ = 0` in Green form (`HasZeroNormalDerivGreen`).

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204,
condition (4.12) and hypothesis C5 (stated there with `χ = 0`). -/
def IsCompatibleH2 (φ₀ σ₀ : (ℝ^N) → ℝ) (Gφ : (ℝ^N) → ℝ^N) (Hφ : (ℝ^N) → (ℝ^N) → ℝ^N)
    (Gσ : (ℝ^N) → ℝ^N) (Hσ : (ℝ^N) → (ℝ^N) → ℝ^N) : Prop :=
  IsW2With 2 M.Ω φ₀ Gφ Hφ ∧ IsW2With 2 M.Ω σ₀ Gσ Hσ ∧ HasZeroNormalDerivGreen M.Ω Gσ Hσ ∧
    ∃ (Gμ : (ℝ^N) → ℝ^N) (Hμ : (ℝ^N) → (ℝ^N) → ℝ^N),
      IsW2With 2 M.Ω (M.chemicalPotential φ₀ σ₀) Gμ Hμ ∧ HasZeroNormalDerivGreen M.Ω Gμ Hμ

/-- **Maximal regular solution on `[0, τ)`.** For exponents `p, ρ, s`: for every `τ' ∈ (0, τ)`,
`φ, σ ∈ E_{2,ρ}(0, τ')` (`IsMaxRegClass`) and `(φ, μ, σ)` with `μ = chemicalPotential φ σ` is a
variational solution on `(0, τ')` for one gradient field `Dμ` of `μ`; for every `t ∈ [0, τ)`,
`(φ t, σ t) ∈ M^{s,p}` with gradients `φ.grad t`, `σ.grad t` (`IsCompatibleWsp`); `t ↦ φ t, σ t`
is continuous on `[0, τ)` in the `W^{s,p}(Ω)` norm (`wspNorm`); and `φ 0 = φ₀`, `σ 0 = σ₀` a.e.

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204,
Definition 3.4 and Theorem 3.10. -/
def IsMaxRegSolution (ρΩ : (ℝ^N) → ℝ) (p ρ s τ : ℝ) (u v : ℝ → (ℝ^N) → ℝ)
    (φ₀ σ₀ : (ℝ^N) → ℝ) (φ σ : SpaceTimeField N) : Prop :=
  (∃ Dμ : ℝ → (ℝ^N) → ℝ^N, ∀ τ' ∈ Ioo 0 τ, IsMaxRegClass M.Ω p ρ τ' φ ∧
      IsMaxRegClass M.Ω p ρ τ' σ ∧
      M.IsStateSolution τ' u v φ₀ σ₀ φ.val (fun t => M.chemicalPotential (φ.val t) (σ.val t))
        σ.val φ.grad Dμ σ.grad) ∧
    (∀ t ∈ Ico 0 τ, M.IsCompatibleWsp ρΩ s p (φ.val t) (σ.val t) (φ.grad t) (σ.grad t)) ∧
    (∀ t ∈ Ico 0 τ, Tendsto (fun t' => wspNorm s p M.Ω (φ.val t' - φ.val t)
        (φ.grad t' - φ.grad t) + wspNorm s p M.Ω (σ.val t' - σ.val t) (σ.grad t' - σ.grad t))
      (𝓝[Ico 0 τ] t) (𝓝 0)) ∧
    φ.val 0 =ᵐ[volume.restrict M.Ω] φ₀ ∧ σ.val 0 =ᵐ[volume.restrict M.Ω] σ₀

/-- **Linearised system around a state.** Around `(φ̄, μ̄, σ̄)` with control `ū` (the system for
`χ = 0`, as in Section 5), for perturbations `(du, dv)` (the source's `(h, k)`), the fields
`ξ, η, ϱ` with gradient fields `Dξ, Dη, Dϱ` satisfy: `ξ, ϱ` lie in the weak class and `η` in
`L^∞(0,T; L²(Ω)) ∩ L²(0,T; H¹(Ω))`; `η = A F''(φ̄) ξ + B a ξ - B J ∗ ξ` a.e. on `Q_T`;
for every time test function `θ` on `(0, T)` and test function `ζ`, with
`L = P'(φ̄)(σ̄ - μ̄) ξ + P(φ̄)(ϱ - η)`, the integrands are integrable on `Q_T` and
`∫ (-ξ ζ θ' + (⟪∇η, ∇ζ⟫ - (L - h'(φ̄) ū ξ - h(φ̄) du) ζ) θ) = 0`,
`∫ (-ϱ ζ θ' + (⟪∇ϱ, ∇ζ⟫ - (-L + dv) ζ) θ) = 0`; and `‖ξ(t)‖_{L²(Ω)}, ‖ϱ(t)‖_{L²(Ω)} → 0` as
`t → 0⁺`.

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204,
system (5.2)–(5.6) and Theorem 5.3. -/
def IsLinearizedSolution (ub φb μb σb du dv ξ η ϱ : ℝ → (ℝ^N) → ℝ)
    (Dξ Dη Dϱ : ℝ → (ℝ^N) → ℝ^N) : Prop :=
  IsWeakClass M.Ω M.T ξ Dξ ∧ IsLinftyL2Class M.Ω M.T η Dη ∧ IsWeakClass M.Ω M.T ϱ Dϱ ∧
    (∀ᵐ z ∂(cylinder M.Ω M.T), η z.1 z.2 = M.A * iteratedDeriv 2 M.F (φb z.1 z.2) * ξ z.1 z.2 +
      M.B * M.kernelMass z.2 * ξ z.1 z.2 - M.B * M.convolve (ξ z.1) z.2) ∧
    (∀ θ : ℝ → ℝ, IsTimeTest M.T θ → ∀ ζ : (ℝ^N) → ℝ, IsTestFunction ζ →
      Integrable (fun z : ℝ × ℝ^N => -(ξ z.1 z.2 * ζ z.2 * deriv θ z.1) +
        (fderiv ℝ ζ z.2 (Dη z.1 z.2) -
          (deriv M.P (φb z.1 z.2) * (σb z.1 z.2 - μb z.1 z.2) * ξ z.1 z.2 +
            M.P (φb z.1 z.2) * (ϱ z.1 z.2 - η z.1 z.2) -
            deriv M.h (φb z.1 z.2) * ub z.1 z.2 * ξ z.1 z.2 - M.h (φb z.1 z.2) * du z.1 z.2) *
            ζ z.2) * θ z.1) (cylinder M.Ω M.T) ∧
      ∫ z, (-(ξ z.1 z.2 * ζ z.2 * deriv θ z.1) +
        (fderiv ℝ ζ z.2 (Dη z.1 z.2) -
          (deriv M.P (φb z.1 z.2) * (σb z.1 z.2 - μb z.1 z.2) * ξ z.1 z.2 +
            M.P (φb z.1 z.2) * (ϱ z.1 z.2 - η z.1 z.2) -
            deriv M.h (φb z.1 z.2) * ub z.1 z.2 * ξ z.1 z.2 - M.h (φb z.1 z.2) * du z.1 z.2) *
            ζ z.2) * θ z.1) ∂(cylinder M.Ω M.T) = 0 ∧
      Integrable (fun z : ℝ × ℝ^N => -(ϱ z.1 z.2 * ζ z.2 * deriv θ z.1) +
        (fderiv ℝ ζ z.2 (Dϱ z.1 z.2) -
          (-(deriv M.P (φb z.1 z.2) * (σb z.1 z.2 - μb z.1 z.2) * ξ z.1 z.2 +
            M.P (φb z.1 z.2) * (ϱ z.1 z.2 - η z.1 z.2)) + dv z.1 z.2) * ζ z.2) * θ z.1)
        (cylinder M.Ω M.T) ∧
      ∫ z, (-(ϱ z.1 z.2 * ζ z.2 * deriv θ z.1) +
        (fderiv ℝ ζ z.2 (Dϱ z.1 z.2) -
          (-(deriv M.P (φb z.1 z.2) * (σb z.1 z.2 - μb z.1 z.2) * ξ z.1 z.2 +
            M.P (φb z.1 z.2) * (ϱ z.1 z.2 - η z.1 z.2)) + dv z.1 z.2) * ζ z.2) * θ z.1)
        ∂(cylinder M.Ω M.T) = 0) ∧
    Tendsto (fun t => eLpNorm (ξ t) 2 (volume.restrict M.Ω)) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun t => eLpNorm (ϱ t) 2 (volume.restrict M.Ω)) (𝓝[>] 0) (𝓝 0)

/-- **Adjoint test weight.** `z_w = (A F''(φ) + B a) w - B J ∗ w`, the function against which
the adjoint variable `q` is tested in the first adjoint equation.

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204,
formulation (5.28) and Remark 5.8. -/
noncomputable def adjointWeight (φ w : (ℝ^N) → ℝ) (x : ℝ^N) : ℝ :=
  (M.A * iteratedDeriv 2 M.F (φ x) + M.B * M.kernelMass x) * w x - M.B * M.convolve w x

/-! ### Structural properties of the model -/

/-- **Symmetry of the non-local operator** (Fornoni, Remark 5.8). If `J` is even,
`J(-z) = J(z)`, and `(x, y) ↦ J(x - y) f(y) g(x)` is integrable on `Ω × Ω`, then
`∫_Ω (J ∗ f) g = ∫_Ω f (J ∗ g)`.

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204, Remark
5.8. -/
theorem integral_convolve_mul_comm (hJ : ∀ z, M.J (-z) = M.J z) {f g : (ℝ^N) → ℝ}
    (hint : Integrable (fun z : (ℝ^N) × ℝ^N => M.J (z.1 - z.2) * f z.2 * g z.1)
      ((volume.restrict M.Ω).prod (volume.restrict M.Ω))) :
    ∫ x in M.Ω, M.convolve f x * g x = ∫ x in M.Ω, f x * M.convolve g x := by
  simp only [convolve]
  calc ∫ x in M.Ω, (∫ y in M.Ω, M.J (x - y) * f y) * g x
      = ∫ x in M.Ω, ∫ y in M.Ω, M.J (x - y) * f y * g x := by
        congr 1; ext x; rw [← integral_mul_const]
    _ = ∫ y in M.Ω, ∫ x in M.Ω, M.J (x - y) * f y * g x := integral_integral_swap hint
    _ = ∫ y in M.Ω, f y * ∫ x in M.Ω, M.J (y - x) * g x := by
        congr 1; ext y; rw [← integral_const_mul]; congr 1; ext x
        rw [show x - y = -(y - x) by abel, hJ]; ring

/-- **Non-local interaction energy identity** (Fornoni, free energy (1.1)). If `J` is even and
`(x, y) ↦ J(x - y) f(x)²`, `J(x - y) f(y) f(x)` and `J(x - y) f(y)²` are integrable on `Ω × Ω`,
then `∫_Ω (a f - J ∗ f) f = ½ ∫∫_{Ω×Ω} J(x - y) (f(x) - f(y))²`, with `a = J ∗ 1`: the non-local
part `B(aφ - J ∗ φ)` of the chemical potential pairs with `φ` to twice the interaction energy
`(B/4) ∫∫ J(x - y)(φ(x) - φ(y))²`.

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204, free
energy (1.1). -/
theorem nonlocal_energy_identity (hJ : ∀ z, M.J (-z) = M.J z) {f : (ℝ^N) → ℝ}
    (h1 : Integrable (fun z : (ℝ^N) × ℝ^N => M.J (z.1 - z.2) * f z.1 ^ 2)
      ((volume.restrict M.Ω).prod (volume.restrict M.Ω)))
    (h2 : Integrable (fun z : (ℝ^N) × ℝ^N => M.J (z.1 - z.2) * f z.2 * f z.1)
      ((volume.restrict M.Ω).prod (volume.restrict M.Ω)))
    (h3 : Integrable (fun z : (ℝ^N) × ℝ^N => M.J (z.1 - z.2) * f z.2 ^ 2)
      ((volume.restrict M.Ω).prod (volume.restrict M.Ω))) :
    ∫ x in M.Ω, (M.kernelMass x * f x - M.convolve f x) * f x =
      1 / 2 * ∫ z, M.J (z.1 - z.2) * (f z.1 - f z.2) ^ 2
        ∂((volume.restrict M.Ω).prod (volume.restrict M.Ω)) := by
  set μ2 := (volume.restrict M.Ω).prod (volume.restrict M.Ω)
  have e1 : ∫ z, M.J (z.1 - z.2) * f z.1 ^ 2 ∂μ2 = ∫ x in M.Ω, M.kernelMass x * f x * f x := by
    rw [integral_prod _ h1]; congr 1; ext x
    simp only [kernelMass]; rw [← integral_mul_const, ← integral_mul_const]; congr 1; ext y; ring
  have e2 : ∫ z, M.J (z.1 - z.2) * f z.2 * f z.1 ∂μ2 = ∫ x in M.Ω, M.convolve f x * f x := by
    rw [integral_prod _ h2]; congr 1; ext x; simp only [convolve]; rw [← integral_mul_const]
  have e3 : ∫ z, M.J (z.1 - z.2) * f z.2 ^ 2 ∂μ2 = ∫ x in M.Ω, M.kernelMass x * f x * f x := by
    rw [integral_prod _ h3, integral_integral_swap (f := fun x y => M.J (x - y) * f y ^ 2) h3]
    congr 1; ext y
    simp only [kernelMass]; rw [← integral_mul_const, ← integral_mul_const]; congr 1; ext x
    rw [show x - y = -(y - x) by abel, hJ]; ring
  have i1 : Integrable (fun x => M.kernelMass x * f x * f x) (volume.restrict M.Ω) := by
    have := h1.integral_prod_left
    refine this.congr (ae_of_all _ fun x => ?_)
    simp only [kernelMass]; rw [← integral_mul_const, ← integral_mul_const]; congr 1; ext y; ring
  have i2 : Integrable (fun x => M.convolve f x * f x) (volume.restrict M.Ω) := by
    have := h2.integral_prod_left
    refine this.congr (ae_of_all _ fun x => ?_)
    simp only [convolve]; rw [← integral_mul_const]
  have hsplit : ∫ z, M.J (z.1 - z.2) * (f z.1 - f z.2) ^ 2 ∂μ2 =
      ∫ z, M.J (z.1 - z.2) * f z.1 ^ 2 ∂μ2 - 2 * ∫ z, M.J (z.1 - z.2) * f z.2 * f z.1 ∂μ2 +
        ∫ z, M.J (z.1 - z.2) * f z.2 ^ 2 ∂μ2 := by
    have e : (fun z : (ℝ^N) × ℝ^N => M.J (z.1 - z.2) * (f z.1 - f z.2) ^ 2) = fun z =>
        (M.J (z.1 - z.2) * f z.1 ^ 2 - 2 * (M.J (z.1 - z.2) * f z.2 * f z.1)) +
          M.J (z.1 - z.2) * f z.2 ^ 2 := by
      ext z; ring
    have h12 : Integrable (fun z : (ℝ^N) × ℝ^N => M.J (z.1 - z.2) * f z.1 ^ 2 -
        2 * (M.J (z.1 - z.2) * f z.2 * f z.1)) μ2 := h1.sub (h2.const_mul 2)
    rw [e, integral_add h12 h3, integral_sub h1 (h2.const_mul 2),
      integral_const_mul]
  rw [hsplit, e1, e2, e3]
  have : ∫ x in M.Ω, (M.kernelMass x * f x - M.convolve f x) * f x =
      (∫ x in M.Ω, M.kernelMass x * f x * f x) - ∫ x in M.Ω, M.convolve f x * f x := by
    rw [← integral_sub i1 i2]; congr 1; ext x; ring
  rw [this]; ring

/-- **Strong monotonicity of the local chemical potential under A3** (Fornoni, A3). Under
hypothesis A3 there is `c₀ > χ²` such that for a.e. `x ∈ Ω` and all `s, t ∈ ℝ`,
`c₀ (s - t)² ≤ (g_x(s) - g_x(t))(s - t)` for `g_x(s) = A F'(s) + B a(x) s`, the local part of the
chemical potential `μ` at `x`.

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204, A3 and
the ellipticity in the proof of Theorem 3.10. -/
theorem A3.strongMono (h : M.A3) : ∃ c₀ : ℝ, M.χ ^ 2 < c₀ ∧
    ∀ᵐ x ∂(volume.restrict M.Ω), ∀ s t : ℝ, c₀ * (s - t) ^ 2 ≤
      (M.A * deriv M.F s + M.B * M.kernelMass x * s -
        (M.A * deriv M.F t + M.B * M.kernelMass x * t)) * (s - t) := by
  obtain ⟨hF, c₀, hc, hx⟩ := h
  refine ⟨c₀, hc, ?_⟩
  filter_upwards [hx] with x hxs
  have hF1 : ContDiff ℝ 1 (deriv M.F) := (contDiff_succ_iff_deriv.1 hF).2.2
  have hd : Differentiable ℝ (deriv M.F) := hF1.differentiable one_ne_zero
  set g : ℝ → ℝ := fun s => M.A * deriv M.F s + M.B * M.kernelMass x * s with hg
  have hgd : Differentiable ℝ g := (hd.const_mul _).add (differentiable_id.const_mul _)
  have hg' : ∀ s, c₀ ≤ deriv g s := by
    intro s
    have hds : deriv g s = M.A * deriv (deriv M.F) s + M.B * M.kernelMass x := by
      have h1 : HasDerivAt g (M.A * deriv (deriv M.F) s + M.B * M.kernelMass x * 1) s :=
        ((hd s).hasDerivAt.const_mul M.A).add ((hasDerivAt_id s).const_mul _)
      rw [h1.deriv, mul_one]
    have h2 : iteratedDeriv 2 M.F = deriv (deriv M.F) := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    rw [hds, ← h2]; exact hxs s
  intro s t
  rcases le_total t s with hts | hst
  · have := mul_sub_le_image_sub_of_le_deriv hgd hg' hts
    simp only [hg] at this
    nlinarith [sub_nonneg.2 hts]
  · have := mul_sub_le_image_sub_of_le_deriv hgd hg' hst
    simp only [hg] at this
    nlinarith [sub_nonneg.2 hst]

end Model

/-! ### The optimal control problem -/

/-- **Box-constrained admissible set on a measure space.** `{u | u ∈ L^∞(μ), lo ≤ u ≤ hi μ-a.e.}`.

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204, the
admissible sets `𝒰_ad`, `𝒱_ad` of problem (CP). -/
def admissible {X : Type*} [MeasurableSpace X] (μ : Measure X) (lo hi : X → ℝ) : Set (X → ℝ) :=
  {u | MemLp u ⊤ μ ∧ ∀ᵐ z ∂μ, lo z ≤ u z ∧ u z ≤ hi z}

/-- **Pointwise projection onto a box.** `projectBox lo hi y = min{hi, max{y, lo}}`.

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204, Remark
5.10. -/
def projectBox (lo hi y : ℝ) : ℝ := min hi (max y lo)

private theorem projectBox_mem {lo hi : ℝ} (h : lo ≤ hi) (y : ℝ) :
    lo ≤ projectBox lo hi y ∧ projectBox lo hi y ≤ hi :=
  ⟨le_min h (le_max_right _ _), min_le_left _ _⟩

private theorem projectBox_vi {lo hi : ℝ} (h : lo ≤ hi) (y : ℝ) {w : ℝ} (hw₁ : lo ≤ w)
    (hw₂ : w ≤ hi) : (y - projectBox lo hi y) * (w - projectBox lo hi y) ≤ 0 := by
  unfold projectBox
  by_cases h1 : y ≤ lo
  · rw [max_eq_right h1, min_eq_right h]; nlinarith
  · push Not at h1
    rw [max_eq_left h1.le]
    by_cases h2 : hi ≤ y
    · rw [min_eq_left h2]; nlinarith
    · push Not at h2
      rw [min_eq_right h2.le]; simp

/-- **Convexity of the admissible set** (Fornoni, Theorem 5.9). `admissible μ lo hi` is convex.

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204, proof of
Theorem 5.9 (`𝒰_ad × 𝒱_ad` is convex). -/
theorem convex_admissible {X : Type*} [MeasurableSpace X] (μ : Measure X) (lo hi : X → ℝ) :
    Convex ℝ (admissible μ lo hi) := by
  intro u hu w hw a b ha hb hab
  refine ⟨(hu.1.const_smul a).add (hw.1.const_smul b), ?_⟩
  filter_upwards [hu.2, hw.2] with z h1 h2
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have e : lo z = a * lo z + b * lo z := by rw [← add_mul, hab, one_mul]
  have e' : hi z = a * hi z + b * hi z := by rw [← add_mul, hab, one_mul]
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

/-- **Non-emptiness of the admissible set** (Fornoni, C3). If `lo ∈ L^∞(μ)` and `lo ≤ hi` a.e.,
then `lo ∈ admissible μ lo hi`.

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204, C3. -/
theorem lower_mem_admissible {X : Type*} [MeasurableSpace X] {μ : Measure X} {lo hi : X → ℝ}
    (hlo : MemLp lo ⊤ μ) (hle : ∀ᵐ z ∂μ, lo z ≤ hi z) : lo ∈ admissible μ lo hi :=
  ⟨hlo, by filter_upwards [hle] with z hz using ⟨le_rfl, hz⟩⟩

/-- **Variational inequality as a pointwise projection** (Fornoni, Remark 5.10).
On a finite measure space, let `α > 0`, `g ∈ L²(μ)`, `lo, hi ∈ L^∞(μ)` with `lo ≤ hi` a.e., and
`ū ∈ admissible μ lo hi`. Then `∫ (g + α ū)(u - ū) dμ ≥ 0` for every `u ∈ admissible μ lo hi`
if and only if `ū = projectBox lo hi (-g/α)` a.e., i.e. `ū = min{hi, max{-g/α, lo}}` a.e.

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204, Remark
5.10. -/
theorem vi_iff_ae_eq_projectBox {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {lo hi g ub : X → ℝ} {α : ℝ} (hα : 0 < α) (hg : MemLp g 2 μ)
    (hlo : MemLp lo ⊤ μ) (hhi : MemLp hi ⊤ μ) (hle : ∀ᵐ z ∂μ, lo z ≤ hi z)
    (hub : ub ∈ admissible μ lo hi) :
    (∀ u ∈ admissible μ lo hi, 0 ≤ ∫ z, (g z + α * ub z) * (u z - ub z) ∂μ) ↔
      ub =ᵐ[μ] fun z => projectBox (lo z) (hi z) (-g z / α) := by
  set us : X → ℝ := fun z => projectBox (lo z) (hi z) (-g z / α) with hus
  have hg1 : Integrable g μ := hg.integrable one_le_two
  have hub1 : Integrable ub μ := hub.1.integrable le_top
  have hus_mem : us ∈ admissible μ lo hi := by
    refine ⟨MemLp.of_le (hlo.norm.add hhi.norm) ?_ ?_, ?_⟩
    · exact (hhi.aestronglyMeasurable.aemeasurable.min
        ((hg.aestronglyMeasurable.aemeasurable.neg.div_const α).max
          hlo.aestronglyMeasurable.aemeasurable)).aestronglyMeasurable
    · filter_upwards [hle] with z hz
      have h1 : lo z ≤ us z ∧ us z ≤ hi z := projectBox_mem hz (-g z / α)
      have h2 : |us z| ≤ |lo z| + |hi z| := abs_le.2
        ⟨by linarith [neg_abs_le (lo z), abs_nonneg (hi z), h1.1],
          by linarith [le_abs_self (hi z), abs_nonneg (lo z), h1.2]⟩
      simpa [Real.norm_eq_abs,
        abs_of_nonneg (add_nonneg (abs_nonneg (lo z)) (abs_nonneg (hi z)))] using h2
    · filter_upwards [hle] with z hz using projectBox_mem hz _
  have hus1 : Integrable us μ := hus_mem.1.integrable le_top
  have key : ∀ᵐ z ∂μ, ∀ w, lo z ≤ w → w ≤ hi z → 0 ≤ (g z + α * us z) * (w - us z) := by
    filter_upwards [hle] with z hz w hw₁ hw₂
    have := projectBox_vi hz (-g z / α) hw₁ hw₂
    have e : g z + α * us z = -α * (-g z / α - us z) := by
      simp only [hus]; field_simp; ring
    rw [e]; nlinarith
  constructor
  · intro hvi
    have h1 := hvi us hus_mem
    have i1 : Integrable (fun z => (g z + α * ub z) * (us z - ub z)) μ :=
      (hg1.add (hub1.const_mul α)).mul_of_top_left (hus_mem.1.sub hub.1)
    have i2 : Integrable (fun z => (g z + α * us z) * (ub z - us z)) μ :=
      (hg1.add (hus1.const_mul α)).mul_of_top_left (hub.1.sub hus_mem.1)
    have h2 : 0 ≤ ∫ z, (g z + α * us z) * (ub z - us z) ∂μ := by
      apply integral_nonneg_of_ae
      filter_upwards [key, hub.2] with z hz hb using hz _ hb.1 hb.2
    have i3 : Integrable (fun z => (ub z - us z) ^ 2) μ := by
      have := (hub1.sub hus1).mul_of_top_left (hub.1.sub hus_mem.1)
      refine this.congr (ae_of_all _ fun z => ?_); simp [sq]
    have hsum : α * ∫ z, (ub z - us z) ^ 2 ∂μ =
        -(∫ z, (g z + α * ub z) * (us z - ub z) ∂μ) -
          ∫ z, (g z + α * us z) * (ub z - us z) ∂μ := by
      have e : ∫ z, α * (ub z - us z) ^ 2 ∂μ = ∫ z, (-((g z + α * ub z) * (us z - ub z)) -
          (g z + α * us z) * (ub z - us z)) ∂μ := by
        congr 1; ext z; ring
      rw [← integral_const_mul, e,
        integral_sub (f := fun z => -((g z + α * ub z) * (us z - ub z))) i1.neg i2, integral_neg]
    have hsq : ∫ z, (ub z - us z) ^ 2 ∂μ = 0 := by
      refine le_antisymm ?_ (integral_nonneg fun z => sq_nonneg _)
      by_contra hc; push Not at hc; nlinarith
    have := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun z => sq_nonneg _) i3).1 hsq
    filter_upwards [this] with z hz
    have : (ub z - us z) ^ 2 = 0 := hz
    nlinarith [sq_nonneg (ub z - us z)]
  · intro heq u hu
    apply integral_nonneg_of_ae
    filter_upwards [heq, key, hu.2] with z hz hk hb
    rw [hz]; exact hk _ hb.1 hb.2

/-- **Tracking-type optimal control problem.** The weights `α_Ω, α_Q, β_Ω, β_Q, α_u, β_v`, the
targets `φ_Ω, σ_Ω` (final) and `φ_Q, σ_Q` (space-time), and the box bounds `u_min, u_max,
v_min, v_max` of problem (CP).

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204,
problem (CP) and hypotheses C1–C3. -/
structure ControlProblem (N : ℕ) where
  /-- weight of the final tumour target -/
  αΩ : ℝ
  /-- weight of the space-time tumour target -/
  αQ : ℝ
  /-- weight of the final nutrient target -/
  βΩ : ℝ
  /-- weight of the space-time nutrient target -/
  βQ : ℝ
  /-- weight of the cytotoxic control cost -/
  αu : ℝ
  /-- weight of the nutrient control cost -/
  βv : ℝ
  /-- final tumour target -/
  φΩ : (ℝ^N) → ℝ
  /-- final nutrient target -/
  σΩ : (ℝ^N) → ℝ
  /-- space-time tumour target -/
  φQ : ℝ → (ℝ^N) → ℝ
  /-- space-time nutrient target -/
  σQ : ℝ → (ℝ^N) → ℝ
  /-- lower bound of `u` -/
  uMin : ℝ → (ℝ^N) → ℝ
  /-- upper bound of `u` -/
  uMax : ℝ → (ℝ^N) → ℝ
  /-- lower bound of `v` -/
  vMin : ℝ → (ℝ^N) → ℝ
  /-- upper bound of `v` -/
  vMax : ℝ → (ℝ^N) → ℝ

namespace ControlProblem

variable (C : ControlProblem N) (M : Model N)

/-- **Hypothesis C1.** All six weights `α_Ω, α_Q, β_Ω, β_Q, α_u, β_v` are nonnegative and not all
zero (the source lists `α_Ω, α_Q, β_Ω, β_Q, β_u`, read here as all six weights of the cost).

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204, C1. -/
def C1 : Prop :=
  0 ≤ C.αΩ ∧ 0 ≤ C.αQ ∧ 0 ≤ C.βΩ ∧ 0 ≤ C.βQ ∧ 0 ≤ C.αu ∧ 0 ≤ C.βv ∧
    ¬(C.αΩ = 0 ∧ C.αQ = 0 ∧ C.βΩ = 0 ∧ C.βQ = 0 ∧ C.αu = 0 ∧ C.βv = 0)

/-- **Hypothesis C2.** `φ_Ω, σ_Ω ∈ L²(Ω)` and `φ_Q, σ_Q ∈ L²(Q_T)`.

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204, C2. -/
def C2 : Prop :=
  MemLp C.φΩ 2 (volume.restrict M.Ω) ∧ MemLp C.σΩ 2 (volume.restrict M.Ω) ∧
    MemLp (uncurry C.φQ) 2 (cylinder M.Ω M.T) ∧ MemLp (uncurry C.σQ) 2 (cylinder M.Ω M.T)

/-- **Hypothesis C3.** `u_min, u_max, v_min, v_max ∈ L^∞(Q_T)` with `u_min ≤ u_max` and
`v_min ≤ v_max` a.e. on `Q_T`.

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204, C3. -/
def C3 : Prop :=
  MemLp (uncurry C.uMin) ⊤ (cylinder M.Ω M.T) ∧ MemLp (uncurry C.uMax) ⊤ (cylinder M.Ω M.T) ∧
    MemLp (uncurry C.vMin) ⊤ (cylinder M.Ω M.T) ∧ MemLp (uncurry C.vMax) ⊤ (cylinder M.Ω M.T) ∧
    (∀ᵐ z ∂(cylinder M.Ω M.T), C.uMin z.1 z.2 ≤ C.uMax z.1 z.2) ∧
    ∀ᵐ z ∂(cylinder M.Ω M.T), C.vMin z.1 z.2 ≤ C.vMax z.1 z.2

/-- **Admissible cytotoxic controls `𝒰_ad`.** `u ∈ L^∞(Q_T)` with `u_min ≤ u ≤ u_max` a.e. on
`Q_T`.

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204, problem
(CP). -/
def Uad : Set (ℝ → (ℝ^N) → ℝ) :=
  {u | uncurry u ∈ admissible (cylinder M.Ω M.T) (uncurry C.uMin) (uncurry C.uMax)}

/-- **Admissible nutrient controls `𝒱_ad`.** `v ∈ L^∞(Q_T)` with `v_min ≤ v ≤ v_max` a.e. on
`Q_T`.

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204, problem
(CP). -/
def Vad : Set (ℝ → (ℝ^N) → ℝ) :=
  {v | uncurry v ∈ admissible (cylinder M.Ω M.T) (uncurry C.vMin) (uncurry C.vMax)}

/-- **Tracking cost.** `𝒥(φ, σ, u, v) = (α_Ω/2)∫_Ω |φ(T) - φ_Ω|² + (α_Q/2)∫_{Q_T} |φ - φ_Q|² +
(β_Ω/2)∫_Ω |σ(T) - σ_Ω|² + (β_Q/2)∫_{Q_T} |σ - σ_Q|² + (α_u/2)∫_{Q_T} |u|² + (β_v/2)∫_{Q_T} |v|²`,
with Bochner integrals (`φ(T) = φ T`).

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204, the cost
functional of problem (CP). -/
noncomputable def cost (φ σ u v : ℝ → (ℝ^N) → ℝ) : ℝ :=
  C.αΩ / 2 * ∫ x in M.Ω, (φ M.T x - C.φΩ x) ^ 2 +
    C.αQ / 2 * ∫ z, (φ z.1 z.2 - C.φQ z.1 z.2) ^ 2 ∂(cylinder M.Ω M.T) +
    C.βΩ / 2 * ∫ x in M.Ω, (σ M.T x - C.σΩ x) ^ 2 +
    C.βQ / 2 * ∫ z, (σ z.1 z.2 - C.σQ z.1 z.2) ^ 2 ∂(cylinder M.Ω M.T) +
    C.αu / 2 * ∫ z, u z.1 z.2 ^ 2 ∂(cylinder M.Ω M.T) +
    C.βv / 2 * ∫ z, v z.1 z.2 ^ 2 ∂(cylinder M.Ω M.T)

/-- **Optimal control of (CP).** `(ū, v̄) ∈ 𝒰_ad × 𝒱_ad` with a strong solution `(φ̄, μ̄, σ̄)` of
the state system for initial data `φ₀, σ₀`, such that `𝒥(φ̄, σ̄, ū, v̄) ≤ 𝒥(φ, σ, u, v)` for every
`(u, v) ∈ 𝒰_ad × 𝒱_ad` and every strong solution `(φ, μ, σ)` for `(u, v)`.

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204,
problem (CP) and Theorem 5.2. -/
def IsOptimalControl (φ₀ σ₀ : (ℝ^N) → ℝ) (ub vb : ℝ → (ℝ^N) → ℝ) (φb μb σb : SpaceTimeField N) :
    Prop :=
  ub ∈ C.Uad M ∧ vb ∈ C.Vad M ∧ M.IsStrongSolution ub vb φ₀ σ₀ φb μb σb ∧
    ∀ u ∈ C.Uad M, ∀ v ∈ C.Vad M, ∀ φ μ σ : SpaceTimeField N,
      M.IsStrongSolution u v φ₀ σ₀ φ μ σ → C.cost M φb.val σb.val ub vb ≤ C.cost M φ.val σ.val u v

/-- **Adjoint system, weak solution.** Around `(φ̄, μ̄, σ̄)` with control `ū` (the system for
`χ = 0`, as in Section 5), the adjoint fields `p, r` with gradient fields `Dp, Dr` lie in the
weak class, and, with `q` eliminated through (5.24) and (5.29),
`⟨q, z⟩ = ⟪∇p, ∇z⟫ + (P(φ̄)(p - r), z)`:

* for every test function `w`, the adjoint weight `z_w = adjointWeight φ̄(t) w` has a weak
  gradient `Z t` on `Ω` for a.e. `t`, and for every time test function `θ` the integrand
  `p w θ' + (⟪∇p, Z⟫ + P(φ̄)(p - r) z_w - P'(φ̄)(σ̄ - μ̄)(p - r) w +`
  `p h'(φ̄) ū w - α_Q(φ̄ - φ_Q) w) θ` is integrable on `Q_T` with integral `0` (equations
  (5.23) and (5.28));
* for all `θ, w`, `r w θ' + (⟪∇r, ∇w⟫ - P(φ̄)(p - r) w - β_Q(σ̄ - σ_Q) w) θ` is integrable on `Q_T`
  with integral `0` (equations (5.25) and (5.30));
* `p(T) = α_Ω(φ̄(T) - φ_Ω)` and `r(T) = β_Ω(σ̄(T) - σ_Ω)` a.e. on `Ω`.

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204,
system (5.23)–(5.27), formulation (5.28)–(5.30) and Theorem 5.7. -/
def IsAdjointSolution (ub φb μb σb p r : ℝ → (ℝ^N) → ℝ) (Dp Dr : ℝ → (ℝ^N) → ℝ^N) : Prop :=
  IsWeakClass M.Ω M.T p Dp ∧ IsWeakClass M.Ω M.T r Dr ∧
    (∀ w : (ℝ^N) → ℝ, IsTestFunction w → ∃ Z : ℝ → (ℝ^N) → ℝ^N,
      (∀ᵐ t ∂(volume.restrict (Ioo 0 M.T)),
        IsWeakGradientOn M.Ω (M.adjointWeight (φb t) w) (Z t)) ∧
      ∀ θ : ℝ → ℝ, IsTimeTest M.T θ →
        Integrable (fun z : ℝ × ℝ^N => p z.1 z.2 * w z.2 * deriv θ z.1 +
          (⟪Dp z.1 z.2, Z z.1 z.2⟫ + M.P (φb z.1 z.2) * (p z.1 z.2 - r z.1 z.2) *
              M.adjointWeight (φb z.1) w z.2 -
            deriv M.P (φb z.1 z.2) * (σb z.1 z.2 - μb z.1 z.2) * (p z.1 z.2 - r z.1 z.2) * w z.2 +
            p z.1 z.2 * deriv M.h (φb z.1 z.2) * ub z.1 z.2 * w z.2 -
            C.αQ * (φb z.1 z.2 - C.φQ z.1 z.2) * w z.2) * θ z.1) (cylinder M.Ω M.T) ∧
        ∫ z, (p z.1 z.2 * w z.2 * deriv θ z.1 +
          (⟪Dp z.1 z.2, Z z.1 z.2⟫ + M.P (φb z.1 z.2) * (p z.1 z.2 - r z.1 z.2) *
              M.adjointWeight (φb z.1) w z.2 -
            deriv M.P (φb z.1 z.2) * (σb z.1 z.2 - μb z.1 z.2) * (p z.1 z.2 - r z.1 z.2) * w z.2 +
            p z.1 z.2 * deriv M.h (φb z.1 z.2) * ub z.1 z.2 * w z.2 -
            C.αQ * (φb z.1 z.2 - C.φQ z.1 z.2) * w z.2) * θ z.1) ∂(cylinder M.Ω M.T) = 0) ∧
    (∀ θ : ℝ → ℝ, IsTimeTest M.T θ → ∀ w : (ℝ^N) → ℝ, IsTestFunction w →
      Integrable (fun z : ℝ × ℝ^N => r z.1 z.2 * w z.2 * deriv θ z.1 +
        (fderiv ℝ w z.2 (Dr z.1 z.2) - M.P (φb z.1 z.2) * (p z.1 z.2 - r z.1 z.2) * w z.2 -
          C.βQ * (σb z.1 z.2 - C.σQ z.1 z.2) * w z.2) * θ z.1) (cylinder M.Ω M.T) ∧
      ∫ z, (r z.1 z.2 * w z.2 * deriv θ z.1 +
        (fderiv ℝ w z.2 (Dr z.1 z.2) - M.P (φb z.1 z.2) * (p z.1 z.2 - r z.1 z.2) * w z.2 -
          C.βQ * (σb z.1 z.2 - C.σQ z.1 z.2) * w z.2) * θ z.1) ∂(cylinder M.Ω M.T) = 0) ∧
    p M.T =ᵐ[volume.restrict M.Ω] (fun x => C.αΩ * (φb M.T x - C.φΩ x)) ∧
    r M.T =ᵐ[volume.restrict M.Ω] (fun x => C.βΩ * (σb M.T x - C.σΩ x))

/-- **First-order variational inequality.** For every `(u, v) ∈ 𝒰_ad × 𝒱_ad`,
`∫_{Q_T} (-h(φ̄) p + α_u ū)(u - ū) + ∫_{Q_T} (r + β_v v̄)(v - v̄) ≥ 0`.

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204,
inequality (5.34). -/
def OptimalityVI (ub vb φb p r : ℝ → (ℝ^N) → ℝ) : Prop :=
  ∀ u ∈ C.Uad M, ∀ v ∈ C.Vad M,
    0 ≤ ∫ z, (-(M.h (φb z.1 z.2) * p z.1 z.2) + C.αu * ub z.1 z.2) * (u z.1 z.2 - ub z.1 z.2)
        ∂(cylinder M.Ω M.T) +
      ∫ z, (r z.1 z.2 + C.βv * vb z.1 z.2) * (v z.1 z.2 - vb z.1 z.2) ∂(cylinder M.Ω M.T)

/-- **Nonnegativity of the tracking cost** (Fornoni, C1). Under C1, `𝒥(φ, σ, u, v) ≥ 0`.

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204, C1 and
the cost functional of problem (CP). -/
theorem cost_nonneg (hC : C.C1) (φ σ u v : ℝ → (ℝ^N) → ℝ) : 0 ≤ C.cost M φ σ u v := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := hC
  unfold cost
  have i : ∀ {α : Type} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ),
      0 ≤ ∫ x, f x ^ 2 ∂μ := fun μ f => integral_nonneg fun x => sq_nonneg _
  have := i (volume.restrict M.Ω) (fun x => φ M.T x - C.φΩ x)
  have := i (cylinder M.Ω M.T) (fun z => φ z.1 z.2 - C.φQ z.1 z.2)
  have := i (volume.restrict M.Ω) (fun x => σ M.T x - C.σΩ x)
  have := i (cylinder M.Ω M.T) (fun z => σ z.1 z.2 - C.σQ z.1 z.2)
  have := i (cylinder M.Ω M.T) (fun z => u z.1 z.2)
  have := i (cylinder M.Ω M.T) (fun z => v z.1 z.2)
  positivity

/-- **Optimal therapy as a projection** (Fornoni, Remark 5.10). Let `Ω` have finite
measure, C3 hold, `α_u > 0`, `β_v > 0`, `(ū, v̄) ∈ 𝒰_ad × 𝒱_ad`, `h(φ̄) p ∈ L²(Q_T)` and
`r ∈ L²(Q_T)`. Then the variational inequality (5.34) (`OptimalityVI`) holds if and only if
`ū = min{u_max, max{α_u⁻¹ h(φ̄) p, u_min}}` and `v̄ = min{v_max, max{-β_v⁻¹ r, v_min}}` a.e. on
`Q_T`.

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204, Remark
5.10. -/
theorem optimalityVI_iff_projection (hΩ : volume M.Ω ≠ ⊤) (hC3 : C.C3 M) (hαu : 0 < C.αu)
    (hβv : 0 < C.βv) {ub vb φb p r : ℝ → (ℝ^N) → ℝ} (hub : ub ∈ C.Uad M) (hvb : vb ∈ C.Vad M)
    (hp : MemLp (fun z : ℝ × ℝ^N => M.h (φb z.1 z.2) * p z.1 z.2) 2 (cylinder M.Ω M.T))
    (hr : MemLp (uncurry r) 2 (cylinder M.Ω M.T)) :
    C.OptimalityVI M ub vb φb p r ↔
      (∀ᵐ z ∂(cylinder M.Ω M.T), ub z.1 z.2 = projectBox (C.uMin z.1 z.2) (C.uMax z.1 z.2)
        (M.h (φb z.1 z.2) * p z.1 z.2 / C.αu)) ∧
      ∀ᵐ z ∂(cylinder M.Ω M.T), vb z.1 z.2 = projectBox (C.vMin z.1 z.2) (C.vMax z.1 z.2)
        (-r z.1 z.2 / C.βv) := by
  have : IsFiniteMeasure (volume.restrict M.Ω) := isFiniteMeasure_restrict.2 hΩ
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) M.T)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  have : IsFiniteMeasure (cylinder M.Ω M.T) := by unfold cylinder; infer_instance
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hC3
  have hU := vi_iff_ae_eq_projectBox (g := fun z : ℝ × ℝ^N => -(M.h (φb z.1 z.2) * p z.1 z.2))
    hαu hp.neg h1 h2 h5 hub
  have hV := vi_iff_ae_eq_projectBox (g := uncurry r) hβv hr h3 h4 h6 hvb
  have hsplit : C.OptimalityVI M ub vb φb p r ↔
      (∀ w ∈ admissible (cylinder M.Ω M.T) (uncurry C.uMin) (uncurry C.uMax),
        0 ≤ ∫ z, (-(M.h (φb z.1 z.2) * p z.1 z.2) + C.αu * ub z.1 z.2) * (w z - ub z.1 z.2)
          ∂(cylinder M.Ω M.T)) ∧
      (∀ w ∈ admissible (cylinder M.Ω M.T) (uncurry C.vMin) (uncurry C.vMax),
        0 ≤ ∫ z, (r z.1 z.2 + C.βv * vb z.1 z.2) * (w z - vb z.1 z.2)
          ∂(cylinder M.Ω M.T)) := by
    constructor
    · intro h
      refine ⟨fun w hw => ?_, fun w hw => ?_⟩
      · have := h (curry w) (by simpa [Uad] using hw) vb hvb
        simpa using this
      · have := h ub hub (curry w) (by simpa [Vad] using hw)
        simpa using this
    · rintro ⟨hu, hv⟩ u hu' v hv'
      have a := hu (uncurry u) hu'
      have b := hv (uncurry v) hv'
      exact add_nonneg a b
  refine hsplit.trans ((and_congr hU hV).trans ?_)
  simp only [Filter.EventuallyEq, neg_neg]
  exact Iff.rfl

end ControlProblem

end Domains.Biology.CancerGenomics.NonlocalCahnHilliardTherapy
