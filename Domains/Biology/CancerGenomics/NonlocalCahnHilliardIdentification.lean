/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.MetricSpace.Bounded
public import MathlibExt.Analysis.PDE.PoissonDirichlet
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Parameter identification in a nonlocal Cahn–Hilliard tumour model

Rocca, Scarpa and Signori identify the proliferation rate `P`, the chemotaxis coefficient `χ`,
the active-transport coefficient `η` and the consumption rate `C` of a nonlocal
Cahn–Hilliard–reaction–diffusion tumour model by optimal control. On a bounded domain
`Ω ⊆ ℝᵈ` and `Q = (0, T) × Ω` the state `(φ, μ, σ)` (phase field, chemical potential, nutrient)
solves, for regularization parameters `ε, τ > 0`,

  `∂ₜ(ε μ + φ) - Δμ = (P σ - A) f(φ)`,
  `μ = τ ∂ₜφ + a φ - J * φ + F'(φ) - χ σ`,
  `∂ₜσ - Δσ + B (σ - σ_S) + C σ f(φ) = -η Δφ`,

with `(J * v)(x) = ∫_Ω J(x - y) v(y) dy`, `a = J * 1`, homogeneous Neumann conditions
`∂ₙμ = η ∂ₙφ = ∂ₙσ = 0` and initial data `(μ₀, φ₀, σ₀)`. The parameters range over the box
`U_ad = [0, P_max] × [0, χ_max] × [0, η_max] × [0, C_max]` and minimize a tracking functional.

This file defines the data, the standing assumptions A1–A7 and C1–C4, the strong solutions of
the state system, the linearized and adjoint systems, the cost functional and the norm of the
state space `X`, and proves elementary properties of the admissible box, the cost and the
nonlocal term, together with the trivial solutions of the linearized and adjoint systems.

## Conventions

* Functions on `Q` are curried, `u t x`, with time first; `cyl Ω T = Ioo 0 T ×ˢ Ω`. Integrals over
  `Q` and `Ω` are Lebesgue (Bochner) integrals, taken to be `0` when the integrand is not
  integrable. `IsWeakSpacePartial` requires local integrability on `Q` of the function and its
  witness; `HasL2Gradient` and `IsNeumannLaplacian` add `L²(Q)` membership of the gradient (and of
  the Laplacian); the primitives require `L²(Q)` membership of the time derivative and `L²(Ω)`
  membership of the initial or terminal value; `HasDualTimeDeriv` requires `u ∈ L²(Q)`; `MemH2On`
  and `MemW21On` require `L²` and `L¹` membership of the function and its witnesses.
* Time derivatives are encoded by primitives: `u t x = u₀ x + ∫₀ᵗ ut s x ds` for a.e.
  `(t, x) ∈ Q`, with `ut ∈ L²(Q)` and `u₀ ∈ L²(Ω)`; backward primitives
  `u t x = uT x - ∫ₜᵀ ut s x ds` carry terminal values.
* Spatial weak derivatives on `Q` are tested against `C^∞` functions with compact support in `Q`.
  A Neumann Laplacian is tested against `C^∞` functions with compact support in `(0, T) × ℝᵈ`,
  which need not vanish on `(0, T) × ∂Ω` (a Green-formula identity).
* `F` is relevant on `(-ℓ, ℓ)` with `ℓ ∈ (0, ∞]`; `F'` and `F''` are `deriv F` and
  `deriv (deriv F)`.
* A control is `u = (P, χ, η, C) ∈ ℝ × ℝ × ℝ × ℝ`, read as `u.1 = P`, `u.2.1 = χ`,
  `u.2.2.1 = η`, `u.2.2.2 = C`.

## References

* E. Rocca, L. Scarpa and A. Signori, "Parameter identification for nonlocal phase field models
  for tumor growth via optimal control and asymptotic analysis", *Math. Models Methods Appl.
  Sci.* 31 (2021) 2643–2694, <https://doi.org/10.1142/s0218202521500585>; preprint
  arXiv:2009.11159v1, whose numbering is used: system (1.6)–(1.10), cost (1.11), box (1.12),
  assumptions A1–A7 and C1–C4 and Definition 2.1 of Section 2.1, Theorem 2.2, the linearized
  system (3.53)–(3.57), the adjoint system (3.70)–(3.74) and Theorem 3.6.
* J. Bedrossian, N. Rodríguez and A. L. Bertozzi, "Local and global well-posedness for
  aggregation equations and Patlak–Keller–Segel models with degenerate diffusion",
  *Nonlinearity* 24 (2011) 1683–1714, Definition 1 (admissible kernels).
-/

@[expose] public section

namespace Domains.Biology.CancerGenomics.NonlocalCahnHilliardIdentification

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsWeakPartialDerivOn MemH1On)

variable {d : ℕ}

/-! ## Domains, test functions and function spaces -/

/-- **Smooth bounded domain.** `Ω ⊆ ℝᵈ` is open, connected and bounded, and has a global `C^∞`
defining function: some `ρ : ℝᵈ → ℝ` of class `C^∞` with `Ω = {ρ < 0}` and `Dρ(x) ≠ 0` whenever
`ρ x = 0`. Smoothness is `ContDiff ℝ ∞`, not the analytic `ContDiff ℝ ⊤`.

Source: Rocca–Scarpa–Signori, arXiv:2009.11159, Section 2.1 ("smooth bounded domain"). -/
def IsSmoothBoundedDomain (Ω : Set (E d)) : Prop :=
  IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω ∧
    ∃ ρ : E d → ℝ, ContDiff ℝ ∞ ρ ∧ Ω = {x | ρ x < 0} ∧ ∀ x, ρ x = 0 → fderiv ℝ ρ x ≠ 0

/-- **Space-time cylinder.** `cyl Ω T = (0, T) × Ω ⊆ ℝ × ℝᵈ`, the set `Q` of the source.

Source: Rocca–Scarpa–Signori, arXiv:2009.11159, Section 2.1. -/
def cyl (Ω : Set (E d)) (T : ℝ) : Set (ℝ × E d) :=
  Ioo 0 T ×ˢ Ω

/-- **Time derivative of a space-time function.** `timeDeriv ψ p = Dψ(p)(1, 0)`.

Source: Rocca–Scarpa–Signori, arXiv:2009.11159, Section 1 (`∂ₜ`). -/
noncomputable def timeDeriv (ψ : ℝ × E d → ℝ) (p : ℝ × E d) : ℝ :=
  fderiv ℝ ψ p (1, 0)

/-- **Spatial partial derivative of a space-time function.** `spaceDeriv i ψ p = Dψ(p)(0, eᵢ)`,
the derivative in the `i`-th space direction.

Source: Rocca–Scarpa–Signori, arXiv:2009.11159, Section 1 (`∇`, `Δ`). -/
noncomputable def spaceDeriv (i : Fin d) (ψ : ℝ × E d → ℝ) (p : ℝ × E d) : ℝ :=
  fderiv ℝ ψ p (0, EuclideanSpace.single i 1)

/-- **Space-time test function.** `ψ : ℝ × ℝᵈ → ℝ` is `C^∞`, compactly supported, with support in
`U`. Smoothness is `ContDiff ℝ ∞`, not the analytic `ContDiff ℝ ⊤`.

Source: used for the weak forms of (3.53)–(3.57) in Rocca–Scarpa–Signori, arXiv:2009.11159. -/
def IsCylTest (U : Set (ℝ × E d)) (ψ : ℝ × E d → ℝ) : Prop :=
  ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ U

/-- **Weak spatial partial derivative on `Q`.** `g` is the weak derivative `∂ᵢu` of `u` on
`Q = cyl Ω T` when both are locally integrable on `Q` and
`∫_Q u ∂ᵢψ = -∫_Q g ψ` for every `C^∞` function `ψ` with compact support in `Q`.

Source: Rocca–Scarpa–Signori, arXiv:2009.11159, Section 2.1 (Sobolev spaces). -/
def IsWeakSpacePartial (Ω : Set (E d)) (T : ℝ) (i : Fin d) (u g : ℝ → E d → ℝ) : Prop :=
  LocallyIntegrableOn (fun p : ℝ × E d => u p.1 p.2) (cyl Ω T) ∧
    LocallyIntegrableOn (fun p : ℝ × E d => g p.1 p.2) (cyl Ω T) ∧
    ∀ ψ, IsCylTest (cyl Ω T) ψ →
      ∫ p in cyl Ω T, u p.1 p.2 * spaceDeriv i ψ p = -∫ p in cyl Ω T, g p.1 p.2 * ψ p

/-- **Spatial gradient in `L²(Q)`.** For every `i`, `Du i ∈ L²(Q)` is the weak derivative `∂ᵢu`
on `Q`.

Source: Rocca–Scarpa–Signori, arXiv:2009.11159, Section 2.1 (`L²(0,T;V)`, `V = H¹(Ω)`). -/
def HasL2Gradient (Ω : Set (E d)) (T : ℝ) (u : ℝ → E d → ℝ) (Du : Fin d → ℝ → E d → ℝ) :
    Prop :=
  ∀ i, MemLp (fun p : ℝ × E d => Du i p.1 p.2) 2 (volume.restrict (cyl Ω T)) ∧
    IsWeakSpacePartial Ω T i u (Du i)

/-- **Neumann Laplacian on `Q`.** `u` has the `L²(Q)` spatial gradient `Du` and
`∫_Q L ψ = -∫_Q ∑ᵢ Duᵢ ∂ᵢψ` for every `C^∞` function `ψ` with compact support in `(0, T) × ℝᵈ`,
where `L ∈ L²(Q)`. The test functions need not vanish on `(0, T) × ∂Ω`.

Source: Rocca–Scarpa–Signori, arXiv:2009.11159, Section 2.1 (`W = {v ∈ H²(Ω) : ∂ₙv = 0}`). -/
def IsNeumannLaplacian (Ω : Set (E d)) (T : ℝ) (u : ℝ → E d → ℝ) (Du : Fin d → ℝ → E d → ℝ)
    (L : ℝ → E d → ℝ) : Prop :=
  HasL2Gradient Ω T u Du ∧ MemLp (fun p : ℝ × E d => L p.1 p.2) 2 (volume.restrict (cyl Ω T)) ∧
    ∀ ψ, IsCylTest (Ioo 0 T ×ˢ univ) ψ →
      ∫ p in cyl Ω T, L p.1 p.2 * ψ p = -∫ p in cyl Ω T, ∑ i, Du i p.1 p.2 * spaceDeriv i ψ p

/-- **Forward primitive.** `u₀ ∈ L²(Ω)`, `ut ∈ L²(Q)` and `u t x = u₀ x + ∫₀ᵗ ut s x ds` for a.e.
`(t, x) ∈ Q`.

Source: Rocca–Scarpa–Signori, arXiv:2009.11159, (1.10), (2.13) and (2.16) (`H¹(0,T;H)`). -/
def IsForwardPrimitive (Ω : Set (E d)) (T : ℝ) (u : ℝ → E d → ℝ) (u₀ : E d → ℝ)
    (ut : ℝ → E d → ℝ) : Prop :=
  MemLp u₀ 2 (volume.restrict Ω) ∧
    MemLp (fun p : ℝ × E d => ut p.1 p.2) 2 (volume.restrict (cyl Ω T)) ∧
    ∀ᵐ p ∂(volume.restrict (cyl Ω T)), u p.1 p.2 = u₀ p.2 + ∫ s in (0 : ℝ)..p.1, ut s p.2

/-- **Backward primitive.** `uT ∈ L²(Ω)`, `ut ∈ L²(Q)` and `u t x = uT x - ∫ₜᵀ ut s x ds` for a.e.
`(t, x) ∈ Q`.

Source: Rocca–Scarpa–Signori, arXiv:2009.11159, (3.74) (terminal conditions). -/
def IsBackwardPrimitive (Ω : Set (E d)) (T : ℝ) (u : ℝ → E d → ℝ) (uT : E d → ℝ)
    (ut : ℝ → E d → ℝ) : Prop :=
  MemLp uT 2 (volume.restrict Ω) ∧
    MemLp (fun p : ℝ × E d => ut p.1 p.2) 2 (volume.restrict (cyl Ω T)) ∧
    ∀ᵐ p ∂(volume.restrict (cyl Ω T)), u p.1 p.2 = uT p.2 - ∫ s in p.1..T, ut s p.2

/-- **`L²(Ω)` norm of a time slice.** `sliceNorm Ω u t = ‖u(t)‖_{L²(Ω)} ∈ [0, ∞]`.

Source: Rocca–Scarpa–Signori, arXiv:2009.11159, Section 2.1 (`‖·‖ = ‖·‖₂`). -/
noncomputable def sliceNorm (Ω : Set (E d)) (u : ℝ → E d → ℝ) (t : ℝ) : ℝ≥0∞ :=
  eLpNorm (u t) 2 (volume.restrict Ω)

/-- **Dual time-derivative bound.** `u ∈ L²(Q)` and, for some `K`,
`|∫_Q u ∂ₜψ| ≤ K (∫_Q ψ² + ∑ᵢ (∂ᵢψ)²)^{1/2}` for every `C^∞` function `ψ` with compact support
in `(0, T) × ℝᵈ`.

Source: Rocca–Scarpa–Signori, arXiv:2009.11159, Theorem 3.2 (`H¹(0,T;V*)`). -/
def HasDualTimeDeriv (Ω : Set (E d)) (T : ℝ) (u : ℝ → E d → ℝ) : Prop :=
  MemLp (fun p : ℝ × E d => u p.1 p.2) 2 (volume.restrict (cyl Ω T)) ∧
  ∃ K : ℝ, ∀ ψ, IsCylTest (Ioo 0 T ×ˢ univ) ψ →
    |∫ p in cyl Ω T, u p.1 p.2 * timeDeriv ψ p| ≤
      K * Real.sqrt (∫ p in cyl Ω T, (ψ p ^ 2 + ∑ i, spaceDeriv i ψ p ^ 2))

/-- **Sobolev space `H²(Ω)`.** `v ∈ L²(Ω)` has weak first derivatives `Dv i ∈ L²(Ω)` on `Ω` and
weak second derivatives `D2v i j = ∂ⱼ Dv i ∈ L²(Ω)` on `Ω`.

Source: Rocca–Scarpa–Signori, arXiv:2009.11159, (2.13) (`φ₀ ∈ H²(Ω)`). -/
def MemH2On (Ω : Set (E d)) (v : E d → ℝ) : Prop :=
  MemLp v 2 (volume.restrict Ω) ∧ ∃ (Dv : Fin d → E d → ℝ) (D2v : Fin d → Fin d → E d → ℝ),
    (∀ i, MemLp (Dv i) 2 (volume.restrict Ω) ∧ IsWeakPartialDerivOn Ω i v (Dv i)) ∧
      ∀ i j, MemLp (D2v i j) 2 (volume.restrict Ω) ∧ IsWeakPartialDerivOn Ω j (Dv i) (D2v i j)

/-- **Sobolev space `W^{2,1}(U)`.** `J ∈ L¹(U)` has weak first derivatives `D1 i ∈ L¹(U)` on `U`
and weak second derivatives `D2 i j = ∂ⱼ D1 i ∈ L¹(U)` on `U`.

Source: Rocca–Scarpa–Signori, arXiv:2009.11159, assumption A7. -/
def MemW21On (U : Set (E d)) (J : E d → ℝ) : Prop :=
  IntegrableOn J U ∧ ∃ (D1 : Fin d → E d → ℝ) (D2 : Fin d → Fin d → E d → ℝ),
    (∀ i, IntegrableOn (D1 i) U ∧ IsWeakPartialDerivOn U i J (D1 i)) ∧
      ∀ i j, IntegrableOn (D2 i j) U ∧ IsWeakPartialDerivOn U j (D1 i) (D2 i j)

/-- **Admissible convolution kernel.** `J` is `C³` on `ℝᵈ \ {0}`; `J x = J̃ ‖x‖` for `x ≠ 0`
with `J̃` non-increasing on `(0, ∞)`; for some `R₀ > 0` both `J̃''` and `r ↦ J̃'(r) / r` are
monotone (non-decreasing or non-increasing) on `(0, R₀)`; and `‖D³J(x)‖ ≤ C_d ‖x‖^{-d-1}` for
some `C_d > 0` and every `x ≠ 0`. The exponent `-d-1` is that of Bedrossian–Rodríguez–Bertozzi,
Definition 1, which the source cites for this notion.

Source: Rocca–Scarpa–Signori, arXiv:2009.11159, Definition 2.1. -/
def IsAdmissibleKernel (J : E d → ℝ) : Prop :=
  ContDiffOn ℝ 3 J {0}ᶜ ∧
    ∃ Jr : ℝ → ℝ, AntitoneOn Jr (Ioi 0) ∧ (∀ x, x ≠ 0 → J x = Jr ‖x‖) ∧
      (∃ R₀ > 0, (MonotoneOn (deriv (deriv Jr)) (Ioo 0 R₀) ∨
          AntitoneOn (deriv (deriv Jr)) (Ioo 0 R₀)) ∧
        (MonotoneOn (fun r => deriv Jr r / r) (Ioo 0 R₀) ∨
          AntitoneOn (fun r => deriv Jr r / r) (Ioo 0 R₀))) ∧
      ∃ Cd > 0, ∀ x, x ≠ 0 → ‖iteratedFDeriv ℝ 3 J x‖ ≤ Cd * ‖x‖ ^ (-(d : ℝ) - 1)

/-! ## Model data and standing assumptions -/

/-- **Data of the nonlocal tumour model.** The domain `Ω`, the horizon `T`, the kernel `J` with a
weak gradient `gradJ`, the half-width `ℓ ∈ (0, ∞]` of the potential's interval `(-ℓ, ℓ)`, the
potential `F`, the proliferation profile `f`, the apoptosis rate `A`, the nutrient supply rate `B`
with supply level `σS`, and the bounds `Pmax, χmax, ηmax, Cmax` of the admissible box.

Source: Rocca–Scarpa–Signori, arXiv:2009.11159, (1.6)–(1.10), (1.12) and assumptions A1–A5. -/
structure ModelData (d : ℕ) where
  /-- Spatial domain. -/
  Ω : Set (E d)
  /-- Final time. -/
  T : ℝ
  /-- Interaction kernel. -/
  J : E d → ℝ
  /-- Weak gradient of the interaction kernel. -/
  gradJ : Fin d → E d → ℝ
  /-- Half-width of the potential's interval `(-ℓ, ℓ)`. -/
  ℓ : ℝ≥0∞
  /-- Potential function. -/
  F : ℝ → ℝ
  /-- Proliferation profile. -/
  f : ℝ → ℝ
  /-- Apoptosis rate. -/
  A : ℝ
  /-- Nutrient supply rate. -/
  B : ℝ
  /-- Pre-existing nutrient level. -/
  σS : ℝ → E d → ℝ
  /-- Upper bound for the proliferation rate. -/
  Pmax : ℝ
  /-- Upper bound for the chemotaxis coefficient. -/
  χmax : ℝ
  /-- Upper bound for the active-transport coefficient. -/
  ηmax : ℝ
  /-- Upper bound for the consumption rate. -/
  Cmax : ℝ

/-- **Interval of the potential.** `potentialDomain ℓ = {r : ℝ | |r| < ℓ} = (-ℓ, ℓ)`, all of `ℝ`
when `ℓ = ∞`.

Source: Rocca–Scarpa–Signori, arXiv:2009.11159, assumption A4. -/
def potentialDomain (ℓ : ℝ≥0∞) : Set ℝ :=
  {r | ENNReal.ofReal |r| < ℓ}

/-- **Right end of the potential's interval.** The filter `r → ℓ⁻`, or `r → +∞` when `ℓ = ∞`.

Source: Rocca–Scarpa–Signori, arXiv:2009.11159, assumption A4. -/
noncomputable def rightEnd (ℓ : ℝ≥0∞) : Filter ℝ :=
  if ℓ = ⊤ then atTop else 𝓝[<] ℓ.toReal

/-- **Left end of the potential's interval.** The filter `r → (-ℓ)⁺`, or `r → -∞` when `ℓ = ∞`.

Source: Rocca–Scarpa–Signori, arXiv:2009.11159, assumption A4. -/
noncomputable def leftEnd (ℓ : ℝ≥0∞) : Filter ℝ :=
  if ℓ = ⊤ then atBot else 𝓝[>] (-ℓ.toReal)

/-- **Nonlocal convolution.** `conv Ω J v x = (J * v)(x) = ∫_Ω J(x - y) v(y) dy`.

Source: Rocca–Scarpa–Signori, arXiv:2009.11159, assumption A5. -/
noncomputable def conv (Ω : Set (E d)) (J v : E d → ℝ) (x : E d) : ℝ :=
  ∫ y in Ω, J (x - y) * v y

/-- **Kernel mass.** `kernelMass Ω J x = a(x) = (J * 1)(x) = ∫_Ω J(x - y) dy`.

Source: Rocca–Scarpa–Signori, arXiv:2009.11159, assumption A5. -/
noncomputable def kernelMass (Ω : Set (E d)) (J : E d → ℝ) (x : E d) : ℝ :=
  ∫ y in Ω, J (x - y)

/-- **Lower kernel mass.** `aLower M = a_* = inf_{x ∈ Ω} a(x)` (a real infimum, `0` for an empty
or unbounded-below range).

Source: Rocca–Scarpa–Signori, arXiv:2009.11159, assumption A5. -/
noncomputable def aLower (M : ModelData d) : ℝ :=
  ⨅ x : M.Ω, kernelMass M.Ω M.J x

/-- **Upper absolute kernel mass.** `aUpper M = a^* = sup_{x ∈ Ω} ∫_Ω |J(x - y)| dy` (a real
supremum, `0` for an empty or unbounded range).

Source: Rocca–Scarpa–Signori, arXiv:2009.11159, assumption A5. -/
noncomputable def aUpper (M : ModelData d) : ℝ :=
  ⨆ x : M.Ω, ∫ y in M.Ω, |M.J (x - y)|

/-- **Upper gradient mass.** `bUpper M = b^* = sup_{x ∈ Ω} ∫_Ω |∇J(x - y)| dy`, with
`|∇J| = (∑ᵢ (gradJ i)²)^{1/2}` (a real supremum, `0` for an empty or unbounded range).

Source: Rocca–Scarpa–Signori, arXiv:2009.11159, assumption A5. -/
noncomputable def bUpper (M : ModelData d) : ℝ :=
  ⨆ x : M.Ω, ∫ y in M.Ω, Real.sqrt (∑ i, M.gradJ i (x - y) ^ 2)

/-- **The constant `c_a`.** `caConst M = max (a^* - a_*) 1`.

Source: Rocca–Scarpa–Signori, arXiv:2009.11159, assumption A5. -/
noncomputable def caConst (M : ModelData d) : ℝ :=
  max (aUpper M - aLower M) 1

/-- **Smallness threshold `ε₀`.** For the convexity constant `C₀`,
`ε₀ = min {1 / (4 c_a), 1 / max {1, a^* - min {a^*, C₀}}, 2 C₀ / (3 (a^* + b^*)²)}`, where the
last term (`+∞` in the source's reading) is omitted when `a^* + b^* = 0`.

Source: Rocca–Scarpa–Signori, arXiv:2009.11159, assumption A6. -/
noncomputable def epsZero (M : ModelData d) (C₀ : ℝ) : ℝ :=
  min (1 / (4 * caConst M))
    (min (1 / max 1 (aUpper M - min (aUpper M) C₀))
      (if aUpper M + bUpper M = 0 then 1 / (4 * caConst M)
        else 2 * C₀ / (3 * (aUpper M + bUpper M) ^ 2)))

/-- **Standing assumptions.** `d ∈ {2, 3}`; `Ω` is a smooth bounded domain and `T > 0`;
A1: `A, B, Pmax, χmax, ηmax, Cmax ≥ 0`; A2: `f ≥ 0` is bounded and Lipschitz; A3:
`σS ∈ L^∞(Q)` with `0 ≤ σS ≤ 1` a.e. in `Q`; A4: `0 < ℓ`, `F` is `C⁴` and nonnegative on
`(-ℓ, ℓ)`, `F'(0) = 0`, and `F'(r) - χmax ηmax r → ±∞` as `r → ±ℓ` from inside; A5: `J` is locally
integrable with the locally integrable weak gradient `gradJ` (`J ∈ W^{1,1}_loc(ℝᵈ)`), `J` is even
a.e., `a ≥ 0` on `Ω`, and the ranges defining `a^*` and `b^*` are bounded above;
A7: `J ∈ W^{2,1}(B_R)` with `R = diam Ω`, or `J` is admissible. The convexity condition
`a_* + F'' ≥ C₀ > 0` of A5 and the range A6 of `ε, τ` are hypotheses of the theorems that use them.

Source: Rocca–Scarpa–Signori, arXiv:2009.11159, Section 2.1, assumptions A1–A5 and A7. -/
structure Assumptions (M : ModelData d) : Prop where
  dim : d = 2 ∨ d = 3
  domain : IsSmoothBoundedDomain M.Ω
  T_pos : 0 < M.T
  A_nonneg : 0 ≤ M.A
  B_nonneg : 0 ≤ M.B
  Pmax_nonneg : 0 ≤ M.Pmax
  χmax_nonneg : 0 ≤ M.χmax
  ηmax_nonneg : 0 ≤ M.ηmax
  Cmax_nonneg : 0 ≤ M.Cmax
  f_nonneg : ∀ r, 0 ≤ M.f r
  f_bounded : ∃ K, ∀ r, |M.f r| ≤ K
  f_lipschitz : ∃ L, LipschitzWith L M.f
  σS_memLp : MemLp (fun p : ℝ × E d => M.σS p.1 p.2) ⊤ (volume.restrict (cyl M.Ω M.T))
  σS_mem : ∀ᵐ p ∂(volume.restrict (cyl M.Ω M.T)), 0 ≤ M.σS p.1 p.2 ∧ M.σS p.1 p.2 ≤ 1
  ℓ_pos : 0 < M.ℓ
  F_contDiffOn : ContDiffOn ℝ 4 M.F (potentialDomain M.ℓ)
  F_nonneg : ∀ r ∈ potentialDomain M.ℓ, 0 ≤ M.F r
  deriv_F_zero : deriv M.F 0 = 0
  F_right : Tendsto (fun r => deriv M.F r - M.χmax * M.ηmax * r) (rightEnd M.ℓ) atTop
  F_left : Tendsto (fun r => deriv M.F r - M.χmax * M.ηmax * r) (leftEnd M.ℓ) atBot
  J_locallyIntegrable : LocallyIntegrable M.J
  gradJ_weak : ∀ i, LocallyIntegrable (M.gradJ i) ∧ IsWeakPartialDerivOn univ i M.J (M.gradJ i)
  J_even : ∀ᵐ x, M.J (-x) = M.J x
  kernelMass_nonneg : ∀ x ∈ M.Ω, 0 ≤ kernelMass M.Ω M.J x
  aUpper_bdd : BddAbove (range fun x : M.Ω => ∫ y in M.Ω, |M.J (x - y)|)
  bUpper_bdd : BddAbove (range fun x : M.Ω => ∫ y in M.Ω, Real.sqrt (∑ i, M.gradJ i (x - y) ^ 2))
  kernel_regular : MemW21On (Metric.ball 0 (Metric.diam M.Ω)) M.J ∨ IsAdmissibleKernel M.J

/-- **Twice boundedly differentiable proliferation profile.** `f` is `C²` and `f`, `f'`, `f''`
are bounded (`f ∈ C²_b(ℝ)`).

Source: Rocca–Scarpa–Signori, arXiv:2009.11159, assumption C4. -/
def IsC2Bounded (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 f ∧ (∃ K, ∀ r, |f r| ≤ K) ∧ (∃ K, ∀ r, |deriv f r| ≤ K) ∧
    ∃ K, ∀ r, |deriv (deriv f) r| ≤ K

/-- **Admissible initial data.** `φ₀ ∈ H²(Ω)`, `μ₀, σ₀ ∈ H¹(Ω) ∩ L^∞(Ω)`, and `|φ₀| ≤ r₀` a.e.
in `Ω` for a level `r₀` with `0 < r₀ < ℓ`.

Source: Rocca–Scarpa–Signori, arXiv:2009.11159, (2.13). -/
def InitialData (M : ModelData d) (φ₀ μ₀ σ₀ : E d → ℝ) (r₀ : ℝ) : Prop :=
  MemH2On M.Ω φ₀ ∧ MemH1On M.Ω μ₀ ∧ MemLp μ₀ ⊤ (volume.restrict M.Ω) ∧ MemH1On M.Ω σ₀ ∧
    MemLp σ₀ ⊤ (volume.restrict M.Ω) ∧ 0 < r₀ ∧ ENNReal.ofReal r₀ < M.ℓ ∧
    ∀ᵐ x ∂(volume.restrict M.Ω), |φ₀ x| ≤ r₀

/-- **Admissible controls.** `Uad M = [0, Pmax] × [0, χmax] × [0, ηmax] × [0, Cmax]`, read as
`(P, χ, η, C)`.

Source: Rocca–Scarpa–Signori, arXiv:2009.11159, (1.12). -/
def Uad (M : ModelData d) : Set (ℝ × ℝ × ℝ × ℝ) :=
  Icc 0 M.Pmax ×ˢ Icc 0 M.χmax ×ˢ Icc 0 M.ηmax ×ˢ Icc 0 M.Cmax

/-! ## The state system -/

/-- **Strong solution of the state system.** For `ε, τ > 0`, initial data `(φ₀, μ₀, σ₀)` and a
control `u = (P, χ, η, C)`, a triple `(φ, μ, σ)` with time derivatives `φt, μt, σt`, gradients
`Dφ, Dμ, Dσ`, Hessian `D2φ`, gradient `Dφt` and Hessian `D2φt` of `φt`, Neumann Laplacians
`Lμ, Lσ` and a separation level `rStar < ℓ`, such that:

* `φt, μt, σt` are the time derivatives of forward primitives `φ, μ, σ` with initial values
  `φ₀, μ₀, σ₀` (`IsForwardPrimitive`);
* `Dφ`, `Dφt` and `D2φ i`, `D2φt i` are `L²(Q)` gradients of `φ`, `φt` and `Dφ i`, `Dφt i`
  (`HasL2Gradient`), `ess sup_t (‖φ(t)‖ + ∑ᵢ ‖∂ᵢφ(t)‖ + ‖φt(t)‖ + ∑ᵢ ‖∂ᵢφt(t)‖)` is finite (norms of
  `L²(Ω)`) and `φt ∈ L^∞(Q)`;
* `η (∫_Q Δφ ψ + ∫_Q ∇φ · ∇ψ) = 0` for every `C^∞` function `ψ` with compact support in
  `(0, T) × ℝᵈ`, where `Δφ = ∑ᵢ D2φ i i`;
* `|φ| ≤ rStar` a.e. in `Q`;
* `Lμ, Lσ` are Neumann Laplacians of `μ, σ` with gradients `Dμ, Dσ` (`IsNeumannLaplacian`),
  `ess sup_t (‖μ(t)‖ + ∑ᵢ ‖∂ᵢμ(t)‖)` and `ess sup_t (‖σ(t)‖ + ∑ᵢ ‖∂ᵢσ(t)‖)` are finite, and
  `μ, σ ∈ L^∞(Q)`;
* a.e. in `Q`: `ε μt + φt - Lμ = (P σ - A) f(φ)`,
  `μ = τ φt + a φ - J * φ + F'(φ) - χ σ` and `σt - Lσ + B (σ - σS) + C σ f(φ) = -η Δφ`.

Source: Rocca–Scarpa–Signori, arXiv:2009.11159, (1.6)–(1.10) and the class (2.14)–(2.16) of
Theorem 2.2. -/
structure StateSolution (M : ModelData d) (ε τ : ℝ) (φ₀ μ₀ σ₀ : E d → ℝ)
    (u : ℝ × ℝ × ℝ × ℝ) where
  /-- Phase field. -/
  φ : ℝ → E d → ℝ
  /-- Chemical potential. -/
  μ : ℝ → E d → ℝ
  /-- Nutrient concentration. -/
  σ : ℝ → E d → ℝ
  /-- Time derivative of `φ`. -/
  φt : ℝ → E d → ℝ
  /-- Time derivative of `μ`. -/
  μt : ℝ → E d → ℝ
  /-- Time derivative of `σ`. -/
  σt : ℝ → E d → ℝ
  /-- Spatial gradient of `φ`. -/
  Dφ : Fin d → ℝ → E d → ℝ
  /-- Spatial Hessian of `φ`. -/
  D2φ : Fin d → Fin d → ℝ → E d → ℝ
  /-- Spatial gradient of `φt`. -/
  Dφt : Fin d → ℝ → E d → ℝ
  /-- Spatial Hessian of `φt`. -/
  D2φt : Fin d → Fin d → ℝ → E d → ℝ
  /-- Spatial gradient of `μ`. -/
  Dμ : Fin d → ℝ → E d → ℝ
  /-- Spatial gradient of `σ`. -/
  Dσ : Fin d → ℝ → E d → ℝ
  /-- Neumann Laplacian of `μ`. -/
  Lμ : ℝ → E d → ℝ
  /-- Neumann Laplacian of `σ`. -/
  Lσ : ℝ → E d → ℝ
  /-- Separation level. -/
  rStar : ℝ
  prim_φ : IsForwardPrimitive M.Ω M.T φ φ₀ φt
  prim_μ : IsForwardPrimitive M.Ω M.T μ μ₀ μt
  prim_σ : IsForwardPrimitive M.Ω M.T σ σ₀ σt
  grad_φ : HasL2Gradient M.Ω M.T φ Dφ
  hess_φ : ∀ i, HasL2Gradient M.Ω M.T (Dφ i) (D2φ i)
  grad_φt : HasL2Gradient M.Ω M.T φt Dφt
  hess_φt : ∀ i, HasL2Gradient M.Ω M.T (Dφt i) (D2φt i)
  lip_φ : essSup (fun t => sliceNorm M.Ω φ t + ∑ i, sliceNorm M.Ω (Dφ i) t + sliceNorm M.Ω φt t +
    ∑ i, sliceNorm M.Ω (Dφt i) t) (volume.restrict (Ioo 0 M.T)) < ⊤
  bdd_φt : MemLp (fun p : ℝ × E d => φt p.1 p.2) ⊤ (volume.restrict (cyl M.Ω M.T))
  neumann_φ : ∀ ψ, IsCylTest (Ioo 0 M.T ×ˢ univ) ψ →
    u.2.2.1 * ((∫ p in cyl M.Ω M.T, (∑ i, D2φ i i p.1 p.2) * ψ p) +
      ∫ p in cyl M.Ω M.T, ∑ i, Dφ i p.1 p.2 * spaceDeriv i ψ p) = 0
  rStar_lt : ENNReal.ofReal rStar < M.ℓ
  sep : ∀ᵐ p ∂(volume.restrict (cyl M.Ω M.T)), |φ p.1 p.2| ≤ rStar
  lap_μ : IsNeumannLaplacian M.Ω M.T μ Dμ Lμ
  lap_σ : IsNeumannLaplacian M.Ω M.T σ Dσ Lσ
  linf_μ : essSup (fun t => sliceNorm M.Ω μ t + ∑ i, sliceNorm M.Ω (Dμ i) t)
    (volume.restrict (Ioo 0 M.T)) < ⊤
  linf_σ : essSup (fun t => sliceNorm M.Ω σ t + ∑ i, sliceNorm M.Ω (Dσ i) t)
    (volume.restrict (Ioo 0 M.T)) < ⊤
  bdd_μ : MemLp (fun p : ℝ × E d => μ p.1 p.2) ⊤ (volume.restrict (cyl M.Ω M.T))
  bdd_σ : MemLp (fun p : ℝ × E d => σ p.1 p.2) ⊤ (volume.restrict (cyl M.Ω M.T))
  eq_μ : ∀ᵐ p ∂(volume.restrict (cyl M.Ω M.T)),
    ε * μt p.1 p.2 + φt p.1 p.2 - Lμ p.1 p.2 = (u.1 * σ p.1 p.2 - M.A) * M.f (φ p.1 p.2)
  eq_φ : ∀ᵐ p ∂(volume.restrict (cyl M.Ω M.T)),
    μ p.1 p.2 = τ * φt p.1 p.2 + kernelMass M.Ω M.J p.2 * φ p.1 p.2 - conv M.Ω M.J (φ p.1) p.2 +
      deriv M.F (φ p.1 p.2) - u.2.1 * σ p.1 p.2
  eq_σ : ∀ᵐ p ∂(volume.restrict (cyl M.Ω M.T)),
    σt p.1 p.2 - Lσ p.1 p.2 + M.B * (σ p.1 p.2 - M.σS p.1 p.2) +
      u.2.2.2 * σ p.1 p.2 * M.f (φ p.1 p.2) = -(u.2.2.1 * ∑ i, D2φ i i p.1 p.2)

variable {M : ModelData d} {ε τ : ℝ} {φ₀ μ₀ σ₀ : E d → ℝ} {u : ℝ × ℝ × ℝ × ℝ}

/-- **Laplacian of the phase field.** `S.lapφ t x = ∑ᵢ S.D2φ i i t x = Δφ(t, x)`.

Source: Rocca–Scarpa–Signori, arXiv:2009.11159, (1.6). -/
noncomputable def StateSolution.lapφ (S : StateSolution M ε τ φ₀ μ₀ σ₀ u) (t : ℝ) (x : E d) :
    ℝ :=
  ∑ i, S.D2φ i i t x

/-- **Terminal phase field.** `S.terminal x = φ₀ x + ∫₀ᵀ φt s x ds`.

Source: Rocca–Scarpa–Signori, arXiv:2009.11159, (1.11) (`φ(T)`). -/
noncomputable def StateSolution.terminal (S : StateSolution M ε τ φ₀ μ₀ σ₀ u) (x : E d) : ℝ :=
  φ₀ x + ∫ s in (0 : ℝ)..M.T, S.φt s x

/-- **Equality almost everywhere on `Q`.** `u = v` a.e. on `cyl Ω T`.

Source: Rocca–Scarpa–Signori, arXiv:2009.11159, Theorem 2.2 (uniqueness). -/
def AEEqOnCyl (Ω : Set (E d)) (T : ℝ) (u v : ℝ → E d → ℝ) : Prop :=
  (fun p : ℝ × E d => u p.1 p.2) =ᵐ[volume.restrict (cyl Ω T)] fun p => v p.1 p.2

/-! ## Cost functional and optimality -/

/-- **Data of the tracking functional.** Targets `φΩ` and `φQ`, weights `βΩ, βQ, αP, αχ, αη, αC`
and prior values `Pstar, χstar, ηstar, Cstar`.

Source: Rocca–Scarpa–Signori, arXiv:2009.11159, (1.11). -/
structure CostData (d : ℕ) where
  /-- Terminal target. -/
  φΩ : E d → ℝ
  /-- Space-time target. -/
  φQ : ℝ → E d → ℝ
  /-- Terminal weight. -/
  βΩ : ℝ
  /-- Space-time weight. -/
  βQ : ℝ
  /-- Weight of the proliferation prior. -/
  αP : ℝ
  /-- Weight of the chemotaxis prior. -/
  αχ : ℝ
  /-- Weight of the active-transport prior. -/
  αη : ℝ
  /-- Weight of the consumption prior. -/
  αC : ℝ
  /-- Prior proliferation rate. -/
  Pstar : ℝ
  /-- Prior chemotaxis coefficient. -/
  χstar : ℝ
  /-- Prior active-transport coefficient. -/
  ηstar : ℝ
  /-- Prior consumption rate. -/
  Cstar : ℝ

/-- **Admissible cost data.** C1: `φΩ ∈ L²(Ω)` and `φQ ∈ L²(Q)`; C2: the six weights are
nonnegative and not all zero; C3: the four prior values are nonnegative.

Source: Rocca–Scarpa–Signori, arXiv:2009.11159, assumptions C1–C3. -/
def CostData.Admissible (c : CostData d) (M : ModelData d) : Prop :=
  MemLp c.φΩ 2 (volume.restrict M.Ω) ∧
    MemLp (fun p : ℝ × E d => c.φQ p.1 p.2) 2 (volume.restrict (cyl M.Ω M.T)) ∧
    0 ≤ c.βΩ ∧ 0 ≤ c.βQ ∧ 0 ≤ c.αP ∧ 0 ≤ c.αχ ∧ 0 ≤ c.αη ∧ 0 ≤ c.αC ∧
    (c.βΩ ≠ 0 ∨ c.βQ ≠ 0 ∨ c.αP ≠ 0 ∨ c.αχ ≠ 0 ∨ c.αη ≠ 0 ∨ c.αC ≠ 0) ∧
    0 ≤ c.Pstar ∧ 0 ≤ c.χstar ∧ 0 ≤ c.ηstar ∧ 0 ≤ c.Cstar

/-- **Prior penalty.** `penalty c u = αP/2 (P - P*)² + αχ/2 (χ - χ*)² + αη/2 (η - η*)² +
αC/2 (C - C*)²` for `u = (P, χ, η, C)`.

Source: Rocca–Scarpa–Signori, arXiv:2009.11159, (1.11). -/
noncomputable def penalty (c : CostData d) (u : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  c.αP / 2 * (u.1 - c.Pstar) ^ 2 + c.αχ / 2 * (u.2.1 - c.χstar) ^ 2 +
    c.αη / 2 * (u.2.2.1 - c.ηstar) ^ 2 + c.αC / 2 * (u.2.2.2 - c.Cstar) ^ 2

/-- **Tracking functional.** For a terminal profile `φT`, a phase field `φ` and a control `u`,
`cost M c φT φ u = βΩ/2 ∫_Ω (φT - φΩ)² + βQ/2 ∫_Q (φ - φQ)² + penalty c u`.

Source: Rocca–Scarpa–Signori, arXiv:2009.11159, (1.11). -/
noncomputable def cost (M : ModelData d) (c : CostData d) (φT : E d → ℝ) (φ : ℝ → E d → ℝ)
    (u : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  c.βΩ / 2 * (∫ x in M.Ω, (φT x - c.φΩ x) ^ 2) +
    c.βQ / 2 * (∫ p in cyl M.Ω M.T, (φ p.1 p.2 - c.φQ p.1 p.2) ^ 2) + penalty c u

/-- **Optimal pair.** `u ∈ U_ad` with strong solution `S` is a minimizer of the identification
problem `(CP)_{ε,τ}`: `cost (S, u) ≤ cost (S', v)` for every `v ∈ U_ad` and every strong solution
`S'` for `v`, with the cost evaluated at the terminal profiles and phase fields.

Source: Rocca–Scarpa–Signori, arXiv:2009.11159, problem `(CP)_{ε,τ}` of Section 1. -/
def IsOptimal (M : ModelData d) (c : CostData d) (S : StateSolution M ε τ φ₀ μ₀ σ₀ u) : Prop :=
  u ∈ Uad M ∧ ∀ v ∈ Uad M, ∀ S' : StateSolution M ε τ φ₀ μ₀ σ₀ v,
    cost M c S.terminal S.φ u ≤ cost M c S'.terminal S'.φ v

/-! ## Linearized and adjoint systems -/

/-- **Solution of the linearized system.** For a strong solution `S` with control
`u = (P, χ, η, C)` and an increment `h = (h_P, h_χ, h_η, h_C)`, a triple `(ξ, ν, ζ)` such that
`ξ` is a forward primitive of `ξt` with initial value `0` with an `L²(Q)` gradient `Dξ` and
`ess sup_t (‖ξ(t)‖ + ∑ᵢ ‖∂ᵢξ(t)‖)` finite (norms of `L²(Ω)`), `ν, ζ` have `L²(Q)` gradients
`Dν, Dζ` and dual time-derivative bounds (`HasDualTimeDeriv`), and, for every `C^∞` function `ψ`
with compact support in `(-∞, T) × ℝᵈ`,

* `-∫_Q (ε ν + ξ) ∂ₜψ + ∫_Q ∇ν · ∇ψ =
  ∫_Q ((P σ - A) f'(φ) ξ + P ζ f(φ) + h_P σ f(φ)) ψ`,
* `-∫_Q ζ ∂ₜψ + ∫_Q ∇ζ · ∇ψ + ∫_Q (B ζ + C (ζ f(φ) + σ f'(φ) ξ) + h_C σ f(φ)) ψ =
  ∫_Q ∇(η ξ + h_η φ) · ∇ψ`,

and `ν = τ ∂ₜξ + a ξ - J * ξ + F''(φ) ξ - χ ζ - h_χ σ` a.e. in `Q`. Test functions need not vanish
at `t = 0` or on `(0, T) × ∂Ω`; in these forms the values `(ε ν + ξ)(0) = 0` and `ζ(0) = 0` and the
boundary conditions `∂ₙν = 0` and `∂ₙζ = ∂ₙ(η ξ + h_η φ)` enter weakly.

Source: Rocca–Scarpa–Signori, arXiv:2009.11159, (3.53)–(3.57) and Theorem 3.2. -/
structure LinearizedSolution (S : StateSolution M ε τ φ₀ μ₀ σ₀ u) (h : ℝ × ℝ × ℝ × ℝ) where
  /-- Linearized phase field. -/
  ξ : ℝ → E d → ℝ
  /-- Linearized chemical potential. -/
  ν : ℝ → E d → ℝ
  /-- Linearized nutrient. -/
  ζ : ℝ → E d → ℝ
  /-- Time derivative of `ξ`. -/
  ξt : ℝ → E d → ℝ
  /-- Spatial gradient of `ξ`. -/
  Dξ : Fin d → ℝ → E d → ℝ
  /-- Spatial gradient of `ν`. -/
  Dν : Fin d → ℝ → E d → ℝ
  /-- Spatial gradient of `ζ`. -/
  Dζ : Fin d → ℝ → E d → ℝ
  prim_ξ : IsForwardPrimitive M.Ω M.T ξ 0 ξt
  grad_ξ : HasL2Gradient M.Ω M.T ξ Dξ
  linf_ξ : essSup (fun t => sliceNorm M.Ω ξ t + ∑ i, sliceNorm M.Ω (Dξ i) t)
    (volume.restrict (Ioo 0 M.T)) < ⊤
  memLp_ν : MemLp (fun p : ℝ × E d => ν p.1 p.2) 2 (volume.restrict (cyl M.Ω M.T))
  grad_ν : HasL2Gradient M.Ω M.T ν Dν
  dual_ν : HasDualTimeDeriv M.Ω M.T ν
  memLp_ζ : MemLp (fun p : ℝ × E d => ζ p.1 p.2) 2 (volume.restrict (cyl M.Ω M.T))
  grad_ζ : HasL2Gradient M.Ω M.T ζ Dζ
  dual_ζ : HasDualTimeDeriv M.Ω M.T ζ
  weak_ν : ∀ ψ, IsCylTest (Iio M.T ×ˢ univ) ψ →
    -(∫ p in cyl M.Ω M.T, (ε * ν p.1 p.2 + ξ p.1 p.2) * timeDeriv ψ p) +
        (∫ p in cyl M.Ω M.T, ∑ i, Dν i p.1 p.2 * spaceDeriv i ψ p) =
      ∫ p in cyl M.Ω M.T, ((u.1 * S.σ p.1 p.2 - M.A) * deriv M.f (S.φ p.1 p.2) * ξ p.1 p.2 +
        u.1 * ζ p.1 p.2 * M.f (S.φ p.1 p.2) + h.1 * S.σ p.1 p.2 * M.f (S.φ p.1 p.2)) * ψ p
  eq_ν : ∀ᵐ p ∂(volume.restrict (cyl M.Ω M.T)),
    ν p.1 p.2 = τ * ξt p.1 p.2 + kernelMass M.Ω M.J p.2 * ξ p.1 p.2 - conv M.Ω M.J (ξ p.1) p.2 +
      deriv (deriv M.F) (S.φ p.1 p.2) * ξ p.1 p.2 - u.2.1 * ζ p.1 p.2 - h.2.1 * S.σ p.1 p.2
  weak_ζ : ∀ ψ, IsCylTest (Iio M.T ×ˢ univ) ψ →
    -(∫ p in cyl M.Ω M.T, ζ p.1 p.2 * timeDeriv ψ p) +
        (∫ p in cyl M.Ω M.T, ∑ i, Dζ i p.1 p.2 * spaceDeriv i ψ p) +
        (∫ p in cyl M.Ω M.T, (M.B * ζ p.1 p.2 + u.2.2.2 * (ζ p.1 p.2 * M.f (S.φ p.1 p.2) +
          S.σ p.1 p.2 * deriv M.f (S.φ p.1 p.2) * ξ p.1 p.2) +
          h.2.2.2 * S.σ p.1 p.2 * M.f (S.φ p.1 p.2)) * ψ p) =
      ∫ p in cyl M.Ω M.T,
        ∑ i, (u.2.2.1 * Dξ i p.1 p.2 + h.2.2.1 * S.Dφ i p.1 p.2) * spaceDeriv i ψ p

/-- **Solution of the adjoint system.** For a strong solution `S` with control `u = (P, χ, η, C)`
and cost data `c`, a triple `(p, q, r)` with time derivatives `pt, qt, rt`, gradients
`Dp, Dr, Dpt, Drt`, Neumann Laplacians `Lp, Lr` and a terminal value `qT` of `q`, such that
`p` and `r` are backward primitives of `pt` and `rt` with terminal value `0`, `q` is a backward
primitive of `qt` with terminal value `qT`, and `τ qT = βΩ (S.terminal - φΩ)` a.e. in `Ω` (in place
of the source's `ε p(T) = 0` and `(p + τ q)(T) = βΩ (φ(T) - φΩ)`, for `ε > 0`); `Lp, Lr` are
Neumann Laplacians of `p, r` with gradients `Dp, Dr`, and `Dpt, Drt` are `L²(Q)` gradients of
`pt, rt`; `ess sup_t` of `‖p(t)‖ + ‖pt(t)‖ + ∑ᵢ ‖∂ᵢp(t)‖ + ‖Lp(t)‖`, of the same sum for `r`, and of
`‖q(t)‖` are finite (norms of `L²(Ω)`); and a.e. in `Q`

* `-(∂ₜp + τ ∂ₜq) + a q - J * q + η Δr + F''(φ) q + C σ f'(φ) r - (P σ - A) f'(φ) p =
  βQ (φ - φQ)`,
* `-ε ∂ₜp - Δp - q = 0`,
* `-∂ₜr - Δr + (B + C f(φ)) r - P f(φ) p - χ q = 0`,

with Neumann Laplacians `Lp`, `Lr` (`IsNeumannLaplacian`) in the role of `Δp`, `Δr`.

Source: Rocca–Scarpa–Signori, arXiv:2009.11159, (3.70)–(3.74) and Theorem 3.4. -/
structure AdjointSolution (c : CostData d) (S : StateSolution M ε τ φ₀ μ₀ σ₀ u) where
  /-- First adjoint variable. -/
  p : ℝ → E d → ℝ
  /-- Second adjoint variable. -/
  q : ℝ → E d → ℝ
  /-- Third adjoint variable. -/
  r : ℝ → E d → ℝ
  /-- Time derivative of `p`. -/
  pt : ℝ → E d → ℝ
  /-- Time derivative of `q`. -/
  qt : ℝ → E d → ℝ
  /-- Time derivative of `r`. -/
  rt : ℝ → E d → ℝ
  /-- Terminal value of `q`. -/
  qT : E d → ℝ
  /-- Spatial gradient of `p`. -/
  Dp : Fin d → ℝ → E d → ℝ
  /-- Spatial gradient of `r`. -/
  Dr : Fin d → ℝ → E d → ℝ
  /-- Spatial gradient of `pt`. -/
  Dpt : Fin d → ℝ → E d → ℝ
  /-- Spatial gradient of `rt`. -/
  Drt : Fin d → ℝ → E d → ℝ
  /-- Neumann Laplacian of `p`. -/
  Lp : ℝ → E d → ℝ
  /-- Neumann Laplacian of `r`. -/
  Lr : ℝ → E d → ℝ
  prim_p : IsBackwardPrimitive M.Ω M.T p 0 pt
  prim_q : IsBackwardPrimitive M.Ω M.T q qT qt
  prim_r : IsBackwardPrimitive M.Ω M.T r 0 rt
  terminal_q : ∀ᵐ x ∂(volume.restrict M.Ω), τ * qT x = c.βΩ * (S.terminal x - c.φΩ x)
  lap_p : IsNeumannLaplacian M.Ω M.T p Dp Lp
  lap_r : IsNeumannLaplacian M.Ω M.T r Dr Lr
  grad_pt : HasL2Gradient M.Ω M.T pt Dpt
  grad_rt : HasL2Gradient M.Ω M.T rt Drt
  linf_p : essSup (fun t => sliceNorm M.Ω p t + sliceNorm M.Ω pt t + ∑ i, sliceNorm M.Ω (Dp i) t +
    sliceNorm M.Ω Lp t) (volume.restrict (Ioo 0 M.T)) < ⊤
  linf_r : essSup (fun t => sliceNorm M.Ω r t + sliceNorm M.Ω rt t + ∑ i, sliceNorm M.Ω (Dr i) t +
    sliceNorm M.Ω Lr t) (volume.restrict (Ioo 0 M.T)) < ⊤
  linf_q : essSup (fun t => sliceNorm M.Ω q t) (volume.restrict (Ioo 0 M.T)) < ⊤
  eq_p : ∀ᵐ x ∂(volume.restrict (cyl M.Ω M.T)),
    -(pt x.1 x.2 + τ * qt x.1 x.2) + kernelMass M.Ω M.J x.2 * q x.1 x.2 -
        conv M.Ω M.J (q x.1) x.2 + u.2.2.1 * Lr x.1 x.2 +
        deriv (deriv M.F) (S.φ x.1 x.2) * q x.1 x.2 +
        u.2.2.2 * S.σ x.1 x.2 * deriv M.f (S.φ x.1 x.2) * r x.1 x.2 -
        (u.1 * S.σ x.1 x.2 - M.A) * deriv M.f (S.φ x.1 x.2) * p x.1 x.2 =
      c.βQ * (S.φ x.1 x.2 - c.φQ x.1 x.2)
  eq_q : ∀ᵐ x ∂(volume.restrict (cyl M.Ω M.T)), -(ε * pt x.1 x.2) - Lp x.1 x.2 - q x.1 x.2 = 0
  eq_r : ∀ᵐ x ∂(volume.restrict (cyl M.Ω M.T)),
    -rt x.1 x.2 - Lr x.1 x.2 + (M.B + u.2.2.2 * M.f (S.φ x.1 x.2)) * r x.1 x.2 -
      u.1 * M.f (S.φ x.1 x.2) * p x.1 x.2 - u.2.1 * q x.1 x.2 = 0

/-- **Left-hand side of the variational inequality.** For a strong solution `S` with control `ū`,
an adjoint solution `adj` and a competitor `v`,
`∫_Q (P - P̄) σ̄ f(φ̄) p + ∫_Q (χ - χ̄) σ̄ q - ∫_Q (η - η̄) Δφ̄ r - ∫_Q (C - C̄) σ̄ f(φ̄) r +
αP (P̄ - P*)(P - P̄) + αχ (χ̄ - χ*)(χ - χ̄) + αη (η̄ - η*)(η - η̄) + αC (C̄ - C*)(C - C̄)`.

Source: Rocca–Scarpa–Signori, arXiv:2009.11159, (3.77) in Theorem 3.6. -/
noncomputable def viLhs (c : CostData d) (S : StateSolution M ε τ φ₀ μ₀ σ₀ u)
    (adj : AdjointSolution c S) (v : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  (∫ x in cyl M.Ω M.T, (v.1 - u.1) * S.σ x.1 x.2 * M.f (S.φ x.1 x.2) * adj.p x.1 x.2) +
    (∫ x in cyl M.Ω M.T, (v.2.1 - u.2.1) * S.σ x.1 x.2 * adj.q x.1 x.2) -
    (∫ x in cyl M.Ω M.T, (v.2.2.1 - u.2.2.1) * S.lapφ x.1 x.2 * adj.r x.1 x.2) -
    (∫ x in cyl M.Ω M.T, (v.2.2.2 - u.2.2.2) * S.σ x.1 x.2 * M.f (S.φ x.1 x.2) * adj.r x.1 x.2) +
    c.αP * (u.1 - c.Pstar) * (v.1 - u.1) + c.αχ * (u.2.1 - c.χstar) * (v.2.1 - u.2.1) +
    c.αη * (u.2.2.1 - c.ηstar) * (v.2.2.1 - u.2.2.1) +
    c.αC * (u.2.2.2 - c.Cstar) * (v.2.2.2 - u.2.2.2)

/-! ## The state space `X` -/

/-- **Norm of `H¹(0,T;L²(Ω))`.** `‖u‖_{L²(Q)} + ‖∂ₜu‖_{L²(Q)}`, minimized over the
representations of `u` as a forward primitive; `∞` when there is none.

Source: Rocca–Scarpa–Signori, arXiv:2009.11159, Theorem 3.3 (the space `X`). -/
noncomputable def h1L2Norm (Ω : Set (E d)) (T : ℝ) (u : ℝ → E d → ℝ) : ℝ≥0∞ :=
  ⨅ (u₀ : E d → ℝ) (ut : ℝ → E d → ℝ) (_ : IsForwardPrimitive Ω T u u₀ ut),
    eLpNorm (fun p : ℝ × E d => u p.1 p.2) 2 (volume.restrict (cyl Ω T)) +
      eLpNorm (fun p : ℝ × E d => ut p.1 p.2) 2 (volume.restrict (cyl Ω T))

/-- **Norm of `L^∞(0,T;L²(Ω))`.** `ess sup_{t ∈ (0,T)} ‖u(t)‖_{L²(Ω)}` for `u` a.e.-strongly
measurable on `Q`; `∞` otherwise.

Source: Rocca–Scarpa–Signori, arXiv:2009.11159, Theorem 3.3 (the space `X`). -/
noncomputable def linfL2Norm (Ω : Set (E d)) (T : ℝ) (u : ℝ → E d → ℝ) : ℝ≥0∞ :=
  ⨅ (_ : AEStronglyMeasurable (fun p : ℝ × E d => u p.1 p.2) (volume.restrict (cyl Ω T))),
    essSup (fun t => sliceNorm Ω u t) (volume.restrict (Ioo 0 T))

/-- **Norm of `L^∞(0,T;H¹(Ω))`.** `ess sup_{t ∈ (0,T)} (‖u(t)‖_{L²(Ω)} + ∑ᵢ ‖∂ᵢu(t)‖_{L²(Ω)})`,
minimized over weak spatial gradients of `u` on `Q`; `∞` when there is none.

Source: Rocca–Scarpa–Signori, arXiv:2009.11159, Theorem 3.3 (the space `X`). -/
noncomputable def linfH1Norm (Ω : Set (E d)) (T : ℝ) (u : ℝ → E d → ℝ) : ℝ≥0∞ :=
  ⨅ (Du : Fin d → ℝ → E d → ℝ) (_ : ∀ i, IsWeakSpacePartial Ω T i u (Du i)),
    essSup (fun t => sliceNorm Ω u t + ∑ i, sliceNorm Ω (Du i) t) (volume.restrict (Ioo 0 T))

/-- **Norm of `L²(0,T;H¹(Ω))`.** `‖u‖_{L²(Q)} + ∑ᵢ ‖∂ᵢu‖_{L²(Q)}`, minimized over weak spatial
gradients of `u` on `Q`; `∞` when there is none.

Source: Rocca–Scarpa–Signori, arXiv:2009.11159, Theorem 3.3 (the space `X`). -/
noncomputable def l2H1Norm (Ω : Set (E d)) (T : ℝ) (u : ℝ → E d → ℝ) : ℝ≥0∞ :=
  ⨅ (Du : Fin d → ℝ → E d → ℝ) (_ : ∀ i, IsWeakSpacePartial Ω T i u (Du i)),
    eLpNorm (fun p : ℝ × E d => u p.1 p.2) 2 (volume.restrict (cyl Ω T)) +
      ∑ i, eLpNorm (fun p : ℝ × E d => Du i p.1 p.2) 2 (volume.restrict (cyl Ω T))

/-- **Norm of the state space `X`.** For
`X = (H¹(0,T;L²(Ω)) ∩ L^∞(0,T;H¹(Ω))) × (L^∞(0,T;L²(Ω)) ∩ L²(0,T;H¹(Ω)))²`,
`xNorm (φ, μ, σ) = ‖φ‖_{H¹(L²)} + ‖φ‖_{L^∞(H¹)} + ‖μ‖_{L^∞(L²)} + ‖μ‖_{L²(H¹)} + ‖σ‖_{L^∞(L²)} +
‖σ‖_{L²(H¹)}`, with each intersection normed by the sum of its two norms.

Source: Rocca–Scarpa–Signori, arXiv:2009.11159, Theorem 3.3. -/
noncomputable def xNorm (Ω : Set (E d)) (T : ℝ) (φ μ σ : ℝ → E d → ℝ) : ℝ≥0∞ :=
  h1L2Norm Ω T φ + linfH1Norm Ω T φ + linfL2Norm Ω T μ + l2H1Norm Ω T μ + linfL2Norm Ω T σ +
    l2H1Norm Ω T σ

/-! ## Elementary properties -/

/-- **The admissible box is compact.** `U_ad` is a compact subset of `ℝ⁴`.

Source: Rocca–Scarpa–Signori, arXiv:2009.11159, remark after (1.12). -/
theorem isCompact_Uad (M : ModelData d) : IsCompact (Uad M) :=
  isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))

/-- **The admissible box is convex.** `U_ad` is a convex subset of `ℝ⁴`.

Source: Rocca–Scarpa–Signori, arXiv:2009.11159, (1.12). -/
theorem convex_Uad (M : ModelData d) : Convex ℝ (Uad M) :=
  (convex_Icc _ _).prod ((convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _)))

/-- **The zero control is admissible.** Under the standing assumptions (`Assumptions M`, of which
only `Pmax, χmax, ηmax, Cmax ≥ 0` from A1 is used), `(0, 0, 0, 0) ∈ U_ad`; in particular `U_ad` is
nonempty.

Source: Rocca–Scarpa–Signori, arXiv:2009.11159, remark after (1.12). -/
theorem zero_mem_Uad (hM : Assumptions M) : ((0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ Uad M :=
  ⟨⟨le_rfl, hM.Pmax_nonneg⟩, ⟨le_rfl, hM.χmax_nonneg⟩, ⟨le_rfl, hM.ηmax_nonneg⟩,
    ⟨le_rfl, hM.Cmax_nonneg⟩⟩

/-- **The tracking functional is nonnegative.** If the cost data satisfy C1–C3
(`c.Admissible M`, of which only the nonnegativity of the weights `βΩ, βQ, αP, αχ, αη, αC` is
used), then `cost M c φT φ u ≥ 0` for every terminal profile `φT`, phase field `φ` and control
`u`.

Source: Rocca–Scarpa–Signori, arXiv:2009.11159, proof of Theorem 3.1. -/
theorem cost_nonneg (c : CostData d) (hc : c.Admissible M) (φT : E d → ℝ)
    (φ : ℝ → E d → ℝ) (v : ℝ × ℝ × ℝ × ℝ) : 0 ≤ cost M c φT φ v := by
  obtain ⟨-, -, hβΩ, hβQ, hαP, hαχ, hαη, hαC, -⟩ := hc
  have h2 : (0 : ℝ) < 2 := two_pos
  have i1 : 0 ≤ ∫ x in M.Ω, (φT x - c.φΩ x) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have i2 : 0 ≤ ∫ p in cyl M.Ω M.T, (φ p.1 p.2 - c.φQ p.1 p.2) ^ 2 :=
    integral_nonneg fun _ => sq_nonneg _
  unfold cost penalty
  have := sq_nonneg (v.1 - c.Pstar)
  have := sq_nonneg (v.2.1 - c.χstar)
  have := sq_nonneg (v.2.2.1 - c.ηstar)
  have := sq_nonneg (v.2.2.2 - c.Cstar)
  have := mul_nonneg (div_nonneg hβΩ h2.le) i1
  have := mul_nonneg (div_nonneg hβQ h2.le) i2
  have := mul_nonneg (div_nonneg hαP h2.le) (sq_nonneg (v.1 - c.Pstar))
  have := mul_nonneg (div_nonneg hαχ h2.le) (sq_nonneg (v.2.1 - c.χstar))
  have := mul_nonneg (div_nonneg hαη h2.le) (sq_nonneg (v.2.2.1 - c.ηstar))
  have := mul_nonneg (div_nonneg hαC h2.le) (sq_nonneg (v.2.2.2 - c.Cstar))
  linarith

/-- **The nonlocal term vanishes on constants.** For every constant `k` and every `x`,
`a(x) k - (J * k)(x) = 0`.

Source: Rocca–Scarpa–Signori, arXiv:2009.11159, assumption A5 (`a = J * 1`). -/
theorem kernelMass_mul_sub_conv_const (Ω : Set (E d)) (J : E d → ℝ) (k : ℝ) (x : E d) :
    kernelMass Ω J x * k - conv Ω J (fun _ => k) x = 0 := by
  simp [kernelMass, conv, integral_mul_const]

/-- **The smallness threshold is positive.** If `C₀ > 0`, then `ε₀ > 0`, so the range
`ε ∈ (0, ε₀)` of assumption A6 is nonempty.

Source: Rocca–Scarpa–Signori, arXiv:2009.11159, assumption A6. -/
theorem epsZero_pos (M : ModelData d) {C₀ : ℝ} (hC₀ : 0 < C₀) : 0 < epsZero M C₀ := by
  have hca : 0 < caConst M := lt_of_lt_of_le one_pos (le_max_right _ _)
  have h1 : 0 < 1 / (4 * caConst M) := by positivity
  have h2 : 0 < 1 / max 1 (aUpper M - min (aUpper M) C₀) :=
    one_div_pos.mpr (lt_of_lt_of_le one_pos (le_max_left _ _))
  have h3 : 0 < (if aUpper M + bUpper M = 0 then 1 / (4 * caConst M)
      else 2 * C₀ / (3 * (aUpper M + bUpper M) ^ 2)) := by
    split_ifs with h
    · exact h1
    · have : 0 < (aUpper M + bUpper M) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 h).symm
      positivity
  exact lt_min h1 (lt_min h2 h3)

/- The integral of a directional derivative of a `C^∞` compactly supported function on `ℝ × ℝᵈ`
vanishes (integration by parts against the constant `1`). -/
private theorem integral_fderiv_apply_eq_zero {ψ : ℝ × E d → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) (v : ℝ × E d) : ∫ p, fderiv ℝ ψ p v = 0 := by
  have : (volume : Measure (ℝ × E d)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure (E d))
  have h1 : Integrable ψ := hψ.continuous.integrable_of_hasCompactSupport hc
  have hd : Continuous fun p => fderiv ℝ ψ p v :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have h2 : Integrable fun p => fderiv ℝ ψ p v :=
    hd.integrable_of_hasCompactSupport (hc.fderiv_apply (𝕜 := ℝ) v)
  have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : ℝ × E d => (1 : ℝ)) (g := ψ) (v := v) (by simp) (by simpa using h2)
    (by simpa using h1) (fun _ _ => differentiableAt_const _)
    (fun x _ => (hψ.differentiable (by simp)).differentiableAt)
  simpa using this

/-- **Constants have zero weak spatial derivatives.** If `Q = cyl Ω T` has finite measure, then
for every constant `k` and every `i`, `0` is the weak derivative `∂ᵢ k` on `Q`.

Source: about the definitions of Rocca–Scarpa–Signori, arXiv:2009.11159,
Section 2.1 (Sobolev spaces). -/
theorem isWeakSpacePartial_const {Ω : Set (E d)} {T : ℝ}
    (hQ : volume (cyl Ω T) ≠ ⊤) (i : Fin d) (k : ℝ) :
    IsWeakSpacePartial Ω T i (fun _ _ => k) (fun _ _ => 0) := by
  have : IsFiniteMeasure (volume.restrict (cyl Ω T)) := isFiniteMeasure_restrict.mpr hQ
  refine ⟨IntegrableOn.locallyIntegrableOn (integrable_const k),
    IntegrableOn.locallyIntegrableOn (integrable_const (0 : ℝ)),
    fun ψ hψ => ?_⟩
  have hsupp : ∀ p ∉ cyl Ω T, k * spaceDeriv i ψ p = 0 := fun p hp => by
    have hpt : p ∉ tsupport ψ := fun h => hp (hψ.2.2 h)
    have : fderiv ℝ ψ p = 0 :=
      Function.notMem_support.mp fun h => hpt (support_fderiv_subset ℝ h)
    simp [spaceDeriv, this]
  change ∫ p in cyl Ω T, k * spaceDeriv i ψ p = -∫ p in cyl Ω T, (0 : ℝ) * ψ p
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hsupp, integral_const_mul]
  simp [spaceDeriv, integral_fderiv_apply_eq_zero hψ.1 hψ.2.1]

/-- **Constants are forward primitives.** If `Ω` and `Q = cyl Ω T` have finite measure, the
constant function `k` on `Q` is the forward primitive with initial value `k` and time
derivative `0`.

Source: about the definitions of Rocca–Scarpa–Signori, arXiv:2009.11159,
Section 2.1 (`H¹(0,T;H)`). -/
theorem isForwardPrimitive_const {Ω : Set (E d)} {T : ℝ} (hΩ : volume Ω ≠ ⊤)
    (hQ : volume (cyl Ω T) ≠ ⊤) (k : ℝ) :
    IsForwardPrimitive Ω T (fun _ _ => k) (fun _ => k) (fun _ _ => 0) := by
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hΩ
  have : IsFiniteMeasure (volume.restrict (cyl Ω T)) := isFiniteMeasure_restrict.mpr hQ
  exact ⟨memLp_const k, memLp_const 0, ae_of_all _ fun p => by simp⟩

/-- **Constants are backward primitives.** If `Ω` and `Q = cyl Ω T` have finite measure, the
constant function `k` on `Q` is the backward primitive with terminal value `k` and time
derivative `0`.

Source: about the definitions of Rocca–Scarpa–Signori, arXiv:2009.11159,
(3.74) (terminal conditions). -/
theorem isBackwardPrimitive_const {Ω : Set (E d)} {T : ℝ} (hΩ : volume Ω ≠ ⊤)
    (hQ : volume (cyl Ω T) ≠ ⊤) (k : ℝ) :
    IsBackwardPrimitive Ω T (fun _ _ => k) (fun _ => k) (fun _ _ => 0) := by
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hΩ
  have : IsFiniteMeasure (volume.restrict (cyl Ω T)) := isFiniteMeasure_restrict.mpr hQ
  exact ⟨memLp_const k, memLp_const 0, ae_of_all _ fun p => by simp⟩

/-- **Constants have zero `L²` gradient.** If `Q = cyl Ω T` has finite measure, the constant
function `k` on `Q` has the spatial gradient `0` in `L²(Q)`.

Source: about the definitions of Rocca–Scarpa–Signori, arXiv:2009.11159,
Section 2.1 (`L²(0,T;V)`). -/
theorem hasL2Gradient_const {Ω : Set (E d)} {T : ℝ} (hQ : volume (cyl Ω T) ≠ ⊤) (k : ℝ) :
    HasL2Gradient Ω T (fun _ _ => k) (fun _ _ _ => 0) := fun i =>
  ⟨MemLp.zero' (p := 2), isWeakSpacePartial_const hQ i k⟩

/-- **Constants have zero Neumann Laplacian.** If `Q = cyl Ω T` has finite measure, the constant
function `k` on `Q` has gradient `0` and Neumann Laplacian `0`.

Source: about the definitions of Rocca–Scarpa–Signori, arXiv:2009.11159,
Section 2.1 (`W`). -/
theorem isNeumannLaplacian_const {Ω : Set (E d)} {T : ℝ} (hQ : volume (cyl Ω T) ≠ ⊤) (k : ℝ) :
    IsNeumannLaplacian Ω T (fun _ _ => k) (fun _ _ _ => 0) (fun _ _ => 0) :=
  ⟨hasL2Gradient_const hQ k, MemLp.zero' (p := 2), fun ψ _ => by simp⟩

/-- **Spatially and temporally constant states.** For `Ω` and `Q` of finite measure, `ℓ > 0`, a
nutrient level `s` and a control `u = (P, χ, η, C)` with `(P s - A) f(0) = 0` and
`B (s - σS) + C s f(0) = 0` a.e. in `Q`: the strong solution `φ ≡ 0`, `μ ≡ F'(0) - χ s`, `σ ≡ s`
with initial data `(0, F'(0) - χ s, s)`, zero time derivatives, gradients and Laplacians and
separation level `0`, for every `ε` and `τ`.

Source: built from the definitions of Rocca–Scarpa–Signori, arXiv:2009.11159, (1.6)–(1.10). -/
noncomputable def StateSolution.ofConst (hΩ : volume M.Ω ≠ ⊤)
    (hQ : volume (cyl M.Ω M.T) ≠ ⊤) (hℓ : 0 < M.ℓ) (s : ℝ)
    (h₁ : (u.1 * s - M.A) * M.f 0 = 0)
    (h₃ : ∀ᵐ p ∂(volume.restrict (cyl M.Ω M.T)),
      M.B * (s - M.σS p.1 p.2) + u.2.2.2 * s * M.f 0 = 0) :
    StateSolution M ε τ (fun _ => 0) (fun _ => deriv M.F 0 - u.2.1 * s) (fun _ => s) u where
  φ := fun _ _ => 0
  μ := fun _ _ => deriv M.F 0 - u.2.1 * s
  σ := fun _ _ => s
  φt := fun _ _ => 0
  μt := fun _ _ => 0
  σt := fun _ _ => 0
  Dφ := fun _ _ _ => 0
  D2φ := fun _ _ _ _ => 0
  Dφt := fun _ _ _ => 0
  D2φt := fun _ _ _ _ => 0
  Dμ := fun _ _ _ => 0
  Dσ := fun _ _ _ => 0
  Lμ := fun _ _ => 0
  Lσ := fun _ _ => 0
  rStar := 0
  prim_φ := isForwardPrimitive_const hΩ hQ 0
  prim_μ := isForwardPrimitive_const hΩ hQ _
  prim_σ := isForwardPrimitive_const hΩ hQ s
  grad_φ := hasL2Gradient_const hQ 0
  hess_φ := fun _ => hasL2Gradient_const hQ 0
  grad_φt := hasL2Gradient_const hQ 0
  hess_φt := fun _ => hasL2Gradient_const hQ 0
  lip_φ := lt_of_le_of_lt (essSup_le_of_ae_le 0 (ae_of_all _ fun t => by simp [sliceNorm]))
      ENNReal.zero_lt_top
  bdd_φt := memLp_top_const 0
  neumann_φ := fun ψ _ => by simp
  rStar_lt := by simpa using hℓ
  sep := ae_of_all _ fun p => by simp
  lap_μ := isNeumannLaplacian_const hQ _
  lap_σ := isNeumannLaplacian_const hQ s
  linf_μ := by
    have : IsFiniteMeasure (volume.restrict M.Ω) := isFiniteMeasure_restrict.mpr hΩ
    exact lt_of_le_of_lt (essSup_le_of_ae_le
      (eLpNorm (fun _ : E d => deriv M.F 0 - u.2.1 * s) 2 (volume.restrict M.Ω))
      (ae_of_all _ fun t => by simp [sliceNorm]))
      (memLp_const (deriv M.F 0 - u.2.1 * s)).eLpNorm_lt_top
  linf_σ := by
    have : IsFiniteMeasure (volume.restrict M.Ω) := isFiniteMeasure_restrict.mpr hΩ
    exact lt_of_le_of_lt (essSup_le_of_ae_le (eLpNorm (fun _ : E d => s) 2 (volume.restrict M.Ω))
      (ae_of_all _ fun t => by simp [sliceNorm])) (memLp_const s).eLpNorm_lt_top
  bdd_μ := memLp_top_const _
  bdd_σ := memLp_top_const s
  eq_μ := ae_of_all _ fun p => by simpa using h₁.symm
  eq_φ := ae_of_all _ fun p => by simp [conv]
  eq_σ := h₃.mono fun p hp => by simpa using hp

/-- **Trivial linearized solution.** For `Ω` and `Q` of finite measure and a strong solution `S`:
the solution `ξ ≡ ν ≡ ζ ≡ 0` (with zero time derivative and gradients) of the linearized system
around `S` for the zero increment `h = 0`.

Source: built from the definitions of Rocca–Scarpa–Signori, arXiv:2009.11159, (3.53)–(3.57). -/
noncomputable def LinearizedSolution.zero (hΩ : volume M.Ω ≠ ⊤)
    (hQ : volume (cyl M.Ω M.T) ≠ ⊤) (S : StateSolution M ε τ φ₀ μ₀ σ₀ u) :
    LinearizedSolution S 0 where
  ξ := fun _ _ => 0
  ν := fun _ _ => 0
  ζ := fun _ _ => 0
  ξt := fun _ _ => 0
  Dξ := fun _ _ _ => 0
  Dν := fun _ _ _ => 0
  Dζ := fun _ _ _ => 0
  prim_ξ := isForwardPrimitive_const hΩ hQ 0
  grad_ξ := hasL2Gradient_const hQ 0
  linf_ξ := lt_of_le_of_lt (essSup_le_of_ae_le 0 (ae_of_all _ fun t => by simp [sliceNorm]))
      ENNReal.zero_lt_top
  memLp_ν := MemLp.zero' (p := 2)
  grad_ν := hasL2Gradient_const hQ 0
  dual_ν := ⟨MemLp.zero' (p := 2), 0, fun ψ _ => by simp⟩
  memLp_ζ := MemLp.zero' (p := 2)
  grad_ζ := hasL2Gradient_const hQ 0
  dual_ζ := ⟨MemLp.zero' (p := 2), 0, fun ψ _ => by simp⟩
  weak_ν := fun ψ _ => by simp
  eq_ν := ae_of_all _ fun p => by simp [conv]
  weak_ζ := fun ψ _ => by simp

/-- **Trivial adjoint solution.** For `Ω` and `Q` of finite measure, cost data `c` and a strong
solution `S` with `βQ (φ - φQ) = 0` a.e. in `Q` and `βΩ (φ(T) - φΩ) = 0` a.e. in `Ω`: the solution
`p ≡ q ≡ r ≡ 0` (with zero time derivatives, gradients, Laplacians and terminal value) of the
adjoint system for `S`.

Source: built from the definitions of Rocca–Scarpa–Signori, arXiv:2009.11159, (3.70)–(3.74). -/
noncomputable def AdjointSolution.zero (hΩ : volume M.Ω ≠ ⊤)
    (hQ : volume (cyl M.Ω M.T) ≠ ⊤) (c : CostData d) (S : StateSolution M ε τ φ₀ μ₀ σ₀ u)
    (hβQ : ∀ᵐ x ∂(volume.restrict (cyl M.Ω M.T)), c.βQ * (S.φ x.1 x.2 - c.φQ x.1 x.2) = 0)
    (hβΩ : ∀ᵐ x ∂(volume.restrict M.Ω), c.βΩ * (S.terminal x - c.φΩ x) = 0) :
    AdjointSolution c S where
  p := fun _ _ => 0
  q := fun _ _ => 0
  r := fun _ _ => 0
  pt := fun _ _ => 0
  qt := fun _ _ => 0
  rt := fun _ _ => 0
  qT := fun _ => 0
  Dp := fun _ _ _ => 0
  Dr := fun _ _ _ => 0
  Dpt := fun _ _ _ => 0
  Drt := fun _ _ _ => 0
  Lp := fun _ _ => 0
  Lr := fun _ _ => 0
  prim_p := isBackwardPrimitive_const hΩ hQ 0
  prim_q := isBackwardPrimitive_const hΩ hQ 0
  prim_r := isBackwardPrimitive_const hΩ hQ 0
  terminal_q := hβΩ.mono fun x hx => by simpa using hx.symm
  lap_p := isNeumannLaplacian_const hQ 0
  lap_r := isNeumannLaplacian_const hQ 0
  grad_pt := hasL2Gradient_const hQ 0
  grad_rt := hasL2Gradient_const hQ 0
  linf_p := lt_of_le_of_lt (essSup_le_of_ae_le 0 (ae_of_all _ fun t => by simp [sliceNorm]))
      ENNReal.zero_lt_top
  linf_r := lt_of_le_of_lt (essSup_le_of_ae_le 0 (ae_of_all _ fun t => by simp [sliceNorm]))
      ENNReal.zero_lt_top
  linf_q := lt_of_le_of_lt (essSup_le_of_ae_le 0 (ae_of_all _ fun t => by simp [sliceNorm]))
      ENNReal.zero_lt_top
  eq_p := hβQ.mono fun x hx => by simpa [conv] using hx.symm
  eq_q := ae_of_all _ fun x => by simp
  eq_r := ae_of_all _ fun x => by simp

end Domains.Biology.CancerGenomics.NonlocalCahnHilliardIdentification
