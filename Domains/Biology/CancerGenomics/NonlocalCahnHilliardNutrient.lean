/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.PoissonDirichlet
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.EMetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Weak solutions of the nonlocal Cahn–Hilliard–nutrient tumour model

Frigeri, Lam and Rocca's nonlocal variant of the Hawkins-Daarud tumour model couples the order
parameter `φ` (tumour minus healthy cell volume fraction, pure phases `φ = ±1`) and the nutrient
concentration `σ` on a domain `Ω ⊆ ℝ³` over a time interval `(0, T)`:

* `φ_t = div (m(φ) ∇μ) + P(φ) (σ + χ (1 - φ) - μ)`,
* `μ = A Ψ'(φ) + B a φ - B J ⋆ φ - χ σ`,
* `σ_t = div (n(φ) ∇(σ + χ (1 - φ))) - P(φ) (σ + χ (1 - φ) - μ)`,

with `a(x) = ∫_Ω J(x - y) dy`, `(J ⋆ φ)(x) = ∫_Ω J(x - y) φ(y) dy` and homogeneous Neumann
conditions. This module defines the model data (`Params`), the hypotheses of the source's
Assumptions 2.1 and 2.2, its weak solutions (Definition 2.1), its free energy `E(φ, σ)` and the
energy dissipation, and proves that spatially homogeneous steady states are weak solutions with
zero dissipation.

## Conventions

* The space dimension is `3`, as in the source. The domain is a bounded connected `C²` domain
  (`IsBoundedC2Domain`): the strict sublevel set of a `C²` function whose derivative does not
  vanish on its zero level set.
* Functions of time and space are curried, `u : ℝ → ℝ³ → ℝ`, and space-time integrals are taken
  over `(0, t) × Ω` for the product Lebesgue measure. Gradients are carried as explicit
  components `Du : Fin 3 → ℝ → ℝ³ → ℝ`, required to be weak gradients in `L²` for almost every
  time.
* The weak formulation is integrated in time: for every `t ∈ [0, T]` and every smooth
  `ζ : ℝ³ → ℝ`, `(φ(t), ζ) = (φ₀, ζ) - ∫₀ᵗ ((m(φ) ∇μ, ∇ζ) - (S, ζ))`, with
  `S = P(φ) (σ + χ (1 - φ) - μ)`, and similarly for `σ`. The test functions need not vanish on
  `∂Ω`, which carries the Neumann conditions. The representative of `φ` and `σ` is fixed by weak
  continuity with values in `L²(Ω)` on `[0, T]` (the space `C_w([0, T]; H)` of the source).
* The dual norm of `(H¹(Ω))′` is taken over smooth test functions with `H¹(Ω)` norm at most `1`.
* Integrals are Lebesgue integrals, `0` when the integrand is not integrable. `IsWeakSolution`
  requires the fluxes and the source term to be integrable on `(0, T) × Ω` and `φ(t)`, `σ(t)` to
  lie in `L²(Ω)`, so that on a bounded `Ω` every integrand of its weak formulation is integrable.

## References

* S. Frigeri, K. F. Lam and E. Rocca, "On a diffuse interface model for tumour growth with
  non-local interactions and degenerate mobilities", preprint, arXiv:1703.03553v1 (2017),
  <https://arxiv.org/abs/1703.03553>: the model (1.2)–(1.3), Section 2.1 (Assumption 2.1
  (A1)–(A8), Definition 2.1 with the weak formulation (2.2), Theorem 2.1 with the energy
  inequality (2.3) and the energy (2.4), Assumption 2.2 (B1)–(B3), Theorem 2.2 with the estimates
  (2.5) and (2.6)).
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn IsWeakPartialDerivOn)

@[expose] public section

namespace Domains.Biology.CancerGenomics.NonlocalCahnHilliardNutrient

/-- **Bounded connected `C²` domain of `ℝ³`.** A set `Ω ⊆ ℝ³` is a bounded connected `C²` domain
when it is connected (in particular nonempty) and bounded, and `Ω = {x | g x < 0}` for a twice
continuously differentiable `g : ℝ³ → ℝ` whose derivative `Dg(x)` is nonzero at every `x` with
`g x = 0`. The `C²` defining function is the regularity convention of this module for the
bounded domain of the source.

Source: S. Frigeri, K. F. Lam and E. Rocca, arXiv:1703.03553v1, Section 1 (the bounded domain
`Ω ⊂ ℝ³` of the model (1.2)–(1.3)). -/
def IsBoundedC2Domain (Ω : Set (E 3)) : Prop :=
  IsConnected Ω ∧ Bornology.IsBounded Ω ∧
    ∃ g : E 3 → ℝ, ContDiff ℝ 2 g ∧ Ω = {x | g x < 0} ∧ ∀ x, g x = 0 → fderiv ℝ g x ≠ 0

/-- **Data of the nonlocal Cahn–Hilliard–nutrient tumour model.** The domain `Ω ⊆ ℝ³`, the
constants `A` and `B` of the chemical potential, the chemotaxis parameter `χ`, the mobilities `m`
(of `φ`) and `n` (of `σ`), the proliferation function `P`, the potential `Ψ` and the interaction
kernel `J : ℝ³ → ℝ`.

Source: S. Frigeri, K. F. Lam and E. Rocca, arXiv:1703.03553v1, Section 1, the system (1.2). -/
structure Params where
  /-- The spatial domain `Ω`. -/
  Ω : Set (E 3)
  /-- The constant `A` in front of `Ψ'(φ)` in the chemical potential. -/
  A : ℝ
  /-- The constant `B` in front of the nonlocal terms of the chemical potential. -/
  B : ℝ
  /-- The chemotaxis parameter `χ`. -/
  χ : ℝ
  /-- The mobility `m` of the order parameter. -/
  m : ℝ → ℝ
  /-- The mobility `n` of the nutrient. -/
  n : ℝ → ℝ
  /-- The proliferation function `P`. -/
  P : ℝ → ℝ
  /-- The potential `Ψ`. -/
  Ψ : ℝ → ℝ
  /-- The interaction kernel `J`. -/
  J : E 3 → ℝ

namespace Params

variable (p : Params)

/-- **Kernel mass.** `a(x) = ∫_Ω J(x - y) dy`.

Source: S. Frigeri, K. F. Lam and E. Rocca, arXiv:1703.03553v1, Section 1, the definition of `a`
after (1.2). -/
noncomputable def kernelMass (x : E 3) : ℝ :=
  ∫ y in p.Ω, p.J (x - y)

/-- **Nonlocal interaction term.** `(J ⋆ u)(x) = ∫_Ω J(x - y) u(y) dy`.

Source: S. Frigeri, K. F. Lam and E. Rocca, arXiv:1703.03553v1, Section 1, the definition of
`J ⋆ φ` after (1.2). -/
noncomputable def kernelConv (u : E 3 → ℝ) (x : E 3) : ℝ :=
  ∫ y in p.Ω, p.J (x - y) * u y

/-- **Supremum of the absolute kernel mass.** `a* = sup_{x ∈ Ω} ∫_Ω |J(x - y)| dy`, the real
supremum of the set of these integrals (`0` when the set is empty or has no upper bound).

Source: S. Frigeri, K. F. Lam and E. Rocca, arXiv:1703.03553v1, Assumption 2.1 (A3). -/
noncomputable def kernelAbsSup : ℝ :=
  sSup ((fun x => ∫ y in p.Ω, |p.J (x - y)|) '' p.Ω)

/-- **Infimum of the kernel mass.** `a_* = inf_{x ∈ Ω} a(x)`, the real infimum of the set of the
values `a(x)`, `x ∈ Ω` (`0` when the set is empty or has no lower bound).

Source: S. Frigeri, K. F. Lam and E. Rocca, arXiv:1703.03553v1, Assumption 2.1 (A5). -/
noncomputable def kernelMassInf : ℝ :=
  sInf (p.kernelMass '' p.Ω)

/-- **Chemical potential.** `μ(x) = A Ψ'(φ(x)) + B a(x) φ(x) - B (J ⋆ φ)(x) - χ σ(x)`, where
`Ψ' = deriv Ψ`.

Source: S. Frigeri, K. F. Lam and E. Rocca, arXiv:1703.03553v1, equation (1.2b) and
Definition 2.1. -/
noncomputable def chemicalPotential (φ σ : E 3 → ℝ) (x : E 3) : ℝ :=
  p.A * deriv p.Ψ (φ x) + p.B * p.kernelMass x * φ x - p.B * p.kernelConv φ x - p.χ * σ x

/-- **Source term.** `S(x) = P(φ(x)) (σ(x) + χ (1 - φ(x)) - μ(x))`, with `μ` the chemical
potential of `(φ, σ)`.

Source: S. Frigeri, K. F. Lam and E. Rocca, arXiv:1703.03553v1, equations (1.2a) and (1.2c). -/
noncomputable def source (φ σ : E 3 → ℝ) (x : E 3) : ℝ :=
  p.P (φ x) * (σ x + p.χ * (1 - φ x) - p.chemicalPotential φ σ x)

/-- **Free energy.**
`E(φ, σ) = ∫_Ω (A Ψ(φ) + (B / 2) a |φ|² - (B / 2) φ (J ⋆ φ) + |σ|² / 2 + χ σ (1 - φ)) dx`.

Source: S. Frigeri, K. F. Lam and E. Rocca, arXiv:1703.03553v1, Theorem 2.1, equation (2.4). -/
noncomputable def freeEnergy (φ σ : E 3 → ℝ) : ℝ :=
  ∫ x in p.Ω, (p.A * p.Ψ (φ x) + p.B / 2 * p.kernelMass x * φ x ^ 2 -
    p.B / 2 * φ x * p.kernelConv φ x + σ x ^ 2 / 2 + p.χ * σ x * (1 - φ x))

/-- **Energy dissipation density.** At `w = (t, x)`, with `∇φ = Dφ`, `∇σ = Dσ`, `∇μ = Dμ` and `μ`
the chemical potential of `(φ t, σ t)`,
`m(φ) |∇μ|² + n(φ) |∇σ - χ ∇φ|² + P(φ) (σ + χ (1 - φ) - μ)²`, where `|v|² = ∑ᵢ vᵢ²`.

Source: S. Frigeri, K. F. Lam and E. Rocca, arXiv:1703.03553v1, Theorem 2.1, the integrands of
(2.3). -/
noncomputable def dissipation (φ σ : ℝ → E 3 → ℝ) (Dφ Dσ Dμ : Fin 3 → ℝ → E 3 → ℝ)
    (w : ℝ × E 3) : ℝ :=
  p.m (φ w.1 w.2) * ∑ i, Dμ i w.1 w.2 ^ 2 +
    p.n (φ w.1 w.2) * ∑ i, (Dσ i w.1 w.2 - p.χ * Dφ i w.1 w.2) ^ 2 +
    p.P (φ w.1 w.2) *
      (σ w.1 w.2 + p.χ * (1 - φ w.1 w.2) - p.chemicalPotential (φ w.1) (σ w.1) w.2) ^ 2

end Params

/-- **`L²` weak gradient on a domain.** `Du = (Du 0, Du 1, Du 2)` is an `L²` weak gradient of
`u` on `Ω` when `u` and every `Du i` lie in `L²(Ω)` and `Du i` is the weak partial derivative
`∂ᵢ u` on `Ω`: `∫_Ω u ∂ᵢψ = -∫_Ω (Du i) ψ` for every `ψ ∈ C_c^∞(Ω)` (`IsWeakPartialDerivOn`).

Source: S. Frigeri, K. F. Lam and E. Rocca, arXiv:1703.03553v1, Section 1, Notation
(`V = H¹(Ω)`). -/
def IsL2WeakGradientOn (Ω : Set (E 3)) (u : E 3 → ℝ) (Du : Fin 3 → E 3 → ℝ) : Prop :=
  MemLp u 2 (volume.restrict Ω) ∧
    ∀ i, MemLp (Du i) 2 (volume.restrict Ω) ∧ IsWeakPartialDerivOn Ω i u (Du i)

/-- **The class `L²(0, T; H¹(Ω))` with named gradient.** The functions `(t, x) ↦ u t x` and
`(t, x) ↦ Du i t x` lie in `L²((0, T) × Ω)`, and for almost every `t ∈ (0, T)` the components
`Du i t` form an `L²` weak gradient of `u t` on `Ω` (`IsL2WeakGradientOn`).

Source: S. Frigeri, K. F. Lam and E. Rocca, arXiv:1703.03553v1, Definition 2.1. -/
def IsL2H1 (Ω : Set (E 3)) (T : ℝ) (u : ℝ → E 3 → ℝ) (Du : Fin 3 → ℝ → E 3 → ℝ) : Prop :=
  MemLp (Function.uncurry u) 2 (volume.restrict (Ioo 0 T ×ˢ Ω)) ∧
    (∀ i, MemLp (Function.uncurry (Du i)) 2 (volume.restrict (Ioo 0 T ×ˢ Ω))) ∧
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), IsL2WeakGradientOn Ω (u t) (fun i => Du i t)

/-- **Weak continuity with values in `L²(Ω)` on `[0, T]`.** For every `t ∈ [0, T]`,
`u t ∈ L²(Ω)`; the values `∫_Ω (u t)²`, `t ∈ [0, T]`, have an upper bound; and for every
`ζ ∈ L²(Ω)` the map `t ↦ ∫_Ω (u t) ζ` is continuous on `[0, T]`.

Source: S. Frigeri, K. F. Lam and E. Rocca, arXiv:1703.03553v1, Definition 2.1 and the remark
after it (the space `C_w([0, T]; H)`). -/
def IsWeaklyContinuousL2On (Ω : Set (E 3)) (T : ℝ) (u : ℝ → E 3 → ℝ) : Prop :=
  (∀ t ∈ Icc 0 T, MemLp (u t) 2 (volume.restrict Ω)) ∧
    BddAbove ((fun t => ∫ x in Ω, u t x ^ 2) '' Icc 0 T) ∧
    ∀ ζ : E 3 → ℝ, MemLp ζ 2 (volume.restrict Ω) →
      ContinuousOn (fun t => ∫ x in Ω, u t x * ζ x) (Icc 0 T)

/-- **Continuity with values in `L²(Ω)` on `[0, T]`.** For every `t₀ ∈ [0, T]`,
`‖u t - u t₀‖_{L²(Ω)} → 0` as `t → t₀` within `[0, T]` (the norm is `eLpNorm _ 2`).

Source: S. Frigeri, K. F. Lam and E. Rocca, arXiv:1703.03553v1, Theorem 2.1 (the space
`C⁰([0, T]; H)`). -/
def IsContinuousL2On (Ω : Set (E 3)) (T : ℝ) (u : ℝ → E 3 → ℝ) : Prop :=
  ∀ t₀ ∈ Icc 0 T,
    Tendsto (fun t => eLpNorm (u t - u t₀) 2 (volume.restrict Ω)) (𝓝[Icc 0 T] t₀) (𝓝 0)

/-- **Squared `H¹(Ω)` norm.** `‖ζ‖²_{H¹(Ω)} = ∫_Ω (ζ² + ∑ᵢ (∂ᵢζ)²)`, with `∂ᵢζ` the classical
partial derivative (`partialDeriv`).

Source: S. Frigeri, K. F. Lam and E. Rocca, arXiv:1703.03553v1, Section 1, Notation
(the norm of `V = H¹(Ω)`). -/
noncomputable def h1NormSq (Ω : Set (E 3)) (ζ : E 3 → ℝ) : ℝ :=
  ∫ x in Ω, (ζ x ^ 2 + ∑ i, partialDeriv i ζ x ^ 2)

/-- **Dual `H¹(Ω)` norm.** `‖f‖_{(H¹)′} = sup {∫_Ω f ζ | ζ : ℝ³ → ℝ is `C^∞` and
‖ζ‖²_{H¹(Ω)} ≤ 1}`, the real supremum of this set of integrals (`0` when it has no upper bound).

Source: S. Frigeri, K. F. Lam and E. Rocca, arXiv:1703.03553v1, Section 1, Notation (the dual
`V′`). -/
noncomputable def h1DualNorm (Ω : Set (E 3)) (f : E 3 → ℝ) : ℝ :=
  sSup ((fun ζ => ∫ x in Ω, f x * ζ x) '' {ζ | ContDiff ℝ ∞ ζ ∧ h1NormSq Ω ζ ≤ 1})

/-- **`L²(0, T; (H¹(Ω))′)` bound of a flux-source functional.** For fluxes `F i` and a density
`f`, there is `g ∈ L²(0, T)` such that for almost every `t ∈ (0, T)` and every `C^∞` function
`ζ : ℝ³ → ℝ`, `|∫_Ω (∑ᵢ F i t ∂ᵢζ + f t ζ)| ≤ g(t) ‖ζ‖_{H¹(Ω)}`.

Source: S. Frigeri, K. F. Lam and E. Rocca, arXiv:1703.03553v1, Theorem 2.1 (the space
`L²(0, T; V′)` of the time derivatives). -/
def IsL2DualFunctional (Ω : Set (E 3)) (T : ℝ) (F : Fin 3 → ℝ → E 3 → ℝ)
    (f : ℝ → E 3 → ℝ) : Prop :=
  ∃ g : ℝ → ℝ, MemLp g 2 (volume.restrict (Ioo 0 T)) ∧
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ ζ : E 3 → ℝ, ContDiff ℝ ∞ ζ →
      |∫ x in Ω, (∑ i, F i t x * partialDeriv i ζ x + f t x * ζ x)| ≤ g t * √(h1NormSq Ω ζ)

/-- **Bounded mobility.** `m` is continuous and there are `m₁, m₂ > 0` with
`m₁ ≤ m(s) ≤ m₂` for every `s ∈ ℝ`.

Source: S. Frigeri, K. F. Lam and E. Rocca, arXiv:1703.03553v1, Assumption 2.1 (A1) and (A2). -/
def IsBoundedMobility (m : ℝ → ℝ) : Prop :=
  Continuous m ∧ ∃ m₁ m₂ : ℝ, 0 < m₁ ∧ 0 < m₂ ∧ ∀ s, m₁ ≤ m s ∧ m s ≤ m₂

namespace Params

variable (p : Params)

/-- **Kernel hypotheses.** The kernel `J` is locally integrable on `ℝ³` with a locally
integrable weak gradient `DJ` (`J ∈ W^{1,1}_loc(ℝ³)`), each `y ↦ DJ i (x - y)` is integrable on
`Ω` for `x ∈ Ω` with `sup_{x ∈ Ω} ∫_Ω |DJ i (x - y)| dy` finite, `J(-z) = J(z)` for every `z`,
`a(x) ≥ 0` for almost every `x ∈ Ω`, and each `y ↦ J(x - y)` is integrable on `Ω` for `x ∈ Ω`
with `a* = sup_{x ∈ Ω} ∫_Ω |J(x - y)| dy` finite.

Source: S. Frigeri, K. F. Lam and E. Rocca, arXiv:1703.03553v1, Assumption 2.1 (A3). -/
structure KernelHypotheses : Prop where
  /-- `J` is locally integrable. -/
  locallyIntegrable : LocallyIntegrable p.J
  /-- `J` has a locally integrable weak gradient with bounded `Ω`-integrals. -/
  weakGradient : ∃ DJ : Fin 3 → E 3 → ℝ, ∀ i, LocallyIntegrable (DJ i) ∧
    IsWeakPartialDerivOn univ i p.J (DJ i) ∧
    ∃ b : ℝ, ∀ x ∈ p.Ω, IntegrableOn (fun y => DJ i (x - y)) p.Ω ∧
      ∫ y in p.Ω, |DJ i (x - y)| ≤ b
  /-- `J` is even. -/
  symm : ∀ z, p.J (-z) = p.J z
  /-- The kernel mass is nonnegative almost everywhere on `Ω`. -/
  kernelMass_nonneg : ∀ᵐ x ∂(volume.restrict p.Ω), 0 ≤ p.kernelMass x
  /-- The `Ω`-integrals of `|J(x - ·)|` are finite and bounded over `x ∈ Ω`. -/
  absMass_bdd : ∃ M : ℝ, ∀ x ∈ p.Ω, IntegrableOn (fun y => p.J (x - y)) p.Ω ∧
    ∫ y in p.Ω, |p.J (x - y)| ≤ M

/-- **Convexity hypothesis on the potential.** `Ψ ∈ C²(ℝ)` and there is `c₀ > χ²` with
`c₀ ≤ A Ψ''(s) + B a(x)` for every `s ∈ ℝ` and almost every `x ∈ Ω`, where
`Ψ'' = deriv (deriv Ψ)`.

Source: S. Frigeri, K. F. Lam and E. Rocca, arXiv:1703.03553v1, Assumption 2.1 (A4). -/
def ConvexityHypothesis : Prop :=
  ContDiff ℝ 2 p.Ψ ∧ ∃ c₀ : ℝ, p.χ ^ 2 < c₀ ∧
    ∀ s : ℝ, ∀ᵐ x ∂(volume.restrict p.Ω), c₀ ≤ p.A * deriv (deriv p.Ψ) s + p.B * p.kernelMass x

/-- **Hypotheses of the existence theorem, with growth exponent `q`.** The mobilities `m` and `n`
are bounded (`IsBoundedMobility`), `J` satisfies `KernelHypotheses`, `Ψ` satisfies
`ConvexityHypothesis`; there are `c₁` and `c₂ > (B (a* - a_*) + χ²) / (2 A)` with
`Ψ(s) ≥ c₂ s² - c₁` for all `s`; there are `z ∈ (1, 2]`, `c₃ > 0` and `c₄ ≥ 0` with
`|Ψ'(s)|^z ≤ c₃ Ψ(s) + c₄` for all `s`; `P` is continuous, `q ∈ [1, 10/3)`, and there is
`c₅ > 0` with `0 ≤ P(s) ≤ c₅ (1 + |s|^q)` for all `s`. Powers with real exponents are
`Real.rpow`.

Source: S. Frigeri, K. F. Lam and E. Rocca, arXiv:1703.03553v1, Assumption 2.1 (A1)–(A7). -/
structure ExistenceHypotheses (q : ℝ) : Prop where
  /-- (A1): bounds on the mobility `m`. -/
  mobility_m : IsBoundedMobility p.m
  /-- (A2): bounds on the mobility `n`. -/
  mobility_n : IsBoundedMobility p.n
  /-- (A3): the kernel hypotheses. -/
  kernel : p.KernelHypotheses
  /-- (A4): the convexity hypothesis. -/
  convexity : p.ConvexityHypothesis
  /-- (A5): at least quadratic growth of `Ψ`. -/
  quadratic_lower : ∃ c₁ c₂ : ℝ,
    (p.B * (p.kernelAbsSup - p.kernelMassInf) + p.χ ^ 2) / (2 * p.A) < c₂ ∧
      ∀ s, c₂ * s ^ 2 - c₁ ≤ p.Ψ s
  /-- (A6): growth of `Ψ'` controlled by `Ψ`. -/
  derivative_growth : ∃ z c₃ c₄ : ℝ, 1 < z ∧ z ≤ 2 ∧ 0 < c₃ ∧ 0 ≤ c₄ ∧
    ∀ s, |deriv p.Ψ s| ^ z ≤ c₃ * p.Ψ s + c₄
  /-- (A7): `P` is continuous. -/
  source_continuous : Continuous p.P
  /-- (A7): the growth exponent lies in `[1, 10/3)`. -/
  exponent : 1 ≤ q ∧ q < 10 / 3
  /-- (A7): `P` is nonnegative with growth of order `q`. -/
  source_growth : ∃ c₅ : ℝ, 0 < c₅ ∧ ∀ s, 0 ≤ p.P s ∧ p.P s ≤ c₅ * (1 + |s| ^ q)

/-- **Admissible initial data.** `φ₀ ∈ L²(Ω)`, `x ↦ Ψ(φ₀(x))` is integrable on `Ω`, and
`σ₀ ∈ L²(Ω)`.

Source: S. Frigeri, K. F. Lam and E. Rocca, arXiv:1703.03553v1, Assumption 2.1 (A8). -/
def IsAdmissibleInitialData (φ₀ σ₀ : E 3 → ℝ) : Prop :=
  MemLp φ₀ 2 (volume.restrict p.Ω) ∧ IntegrableOn (fun x => p.Ψ (φ₀ x)) p.Ω ∧
    MemLp σ₀ 2 (volume.restrict p.Ω)

/-- **Hypotheses of the continuous-dependence theorem, with exponent `r`.** `J` satisfies
`KernelHypotheses`; `m = n = 1`; `P` is Lipschitz and bounded; `Ψ` satisfies
`ConvexityHypothesis`; `r ∈ [0, 4/3]`, and there is `c₆ > 0` with
`|Ψ'(s₁) - Ψ'(s₂)| ≤ c₆ (1 + |s₁|^r + |s₂|^r) |s₁ - s₂|` for all `s₁, s₂` (`Real.rpow`).

Source: S. Frigeri, K. F. Lam and E. Rocca, arXiv:1703.03553v1, Assumption 2.2 (B1)–(B3) and
Theorem 2.2. -/
structure ContinuousDependenceHypotheses (r : ℝ) : Prop where
  /-- (A3): the kernel hypotheses. -/
  kernel : p.KernelHypotheses
  /-- (B1): `m = 1`. -/
  mobility_m : p.m = fun _ => 1
  /-- (B1): `n = 1`. -/
  mobility_n : p.n = fun _ => 1
  /-- (B2): `P` is Lipschitz. -/
  source_lipschitz : ∃ L, LipschitzWith L p.P
  /-- (B2): `P` is bounded. -/
  source_bounded : ∃ M : ℝ, ∀ s, |p.P s| ≤ M
  /-- (B3): the convexity hypothesis (A4). -/
  convexity : p.ConvexityHypothesis
  /-- (B3): the exponent lies in `[0, 4/3]`. -/
  exponent : 0 ≤ r ∧ r ≤ 4 / 3
  /-- (B3): the local Lipschitz bound on `Ψ'`. -/
  derivative_lipschitz : ∃ c₆ : ℝ, 0 < c₆ ∧ ∀ s₁ s₂,
    |deriv p.Ψ s₁ - deriv p.Ψ s₂| ≤ c₆ * (1 + |s₁| ^ r + |s₂| ^ r) * |s₁ - s₂|

/-- **Weak solution on `[0, T]`.** With `μ t = chemicalPotential (φ t) (σ t)`,
`S = P(φ) (σ + χ (1 - φ) - μ)` (`source`) and `Q = (0, T) × Ω`:

* `φ`, `σ` and `μ` lie in `L²(0, T; H¹(Ω))` with gradients `Dφ`, `Dσ`, `Dμ` (`IsL2H1`);
* `φ` and `σ` are weakly continuous with values in `L²(Ω)` on `[0, T]`
  (`IsWeaklyContinuousL2On`), with `φ 0 = φ₀` and `σ 0 = σ₀` almost everywhere on `Ω`;
* the fluxes `m(φ) Dμ i` and `n(φ) (Dσ i - χ Dφ i)` and the source `S` are integrable on `Q`;
* for every `t ∈ [0, T]` and every `C^∞` function `ζ : ℝ³ → ℝ`,
  `∫_Ω φ(t) ζ = ∫_Ω φ₀ ζ - ∫_{(0,t) × Ω} (m(φ) ∑ᵢ Dμ i ∂ᵢζ - S ζ)` and
  `∫_Ω σ(t) ζ = ∫_Ω σ₀ ζ - ∫_{(0,t) × Ω} (n(φ) ∑ᵢ (Dσ i - χ Dφ i) ∂ᵢζ + S ζ)`.

Source: S. Frigeri, K. F. Lam and E. Rocca, arXiv:1703.03553v1, Definition 2.1 with the weak
formulation (2.2a)–(2.2b). -/
structure IsWeakSolution (T : ℝ) (φ₀ σ₀ : E 3 → ℝ) (φ σ : ℝ → E 3 → ℝ)
    (Dφ Dσ Dμ : Fin 3 → ℝ → E 3 → ℝ) : Prop where
  /-- `φ ∈ L²(0, T; H¹(Ω))` with gradient `Dφ`. -/
  phi_mem : IsL2H1 p.Ω T φ Dφ
  /-- `σ ∈ L²(0, T; H¹(Ω))` with gradient `Dσ`. -/
  sigma_mem : IsL2H1 p.Ω T σ Dσ
  /-- `μ ∈ L²(0, T; H¹(Ω))` with gradient `Dμ`. -/
  mu_mem : IsL2H1 p.Ω T (fun t => p.chemicalPotential (φ t) (σ t)) Dμ
  /-- `φ ∈ C_w([0, T]; L²(Ω))`. -/
  phi_weaklyContinuous : IsWeaklyContinuousL2On p.Ω T φ
  /-- `σ ∈ C_w([0, T]; L²(Ω))`. -/
  sigma_weaklyContinuous : IsWeaklyContinuousL2On p.Ω T σ
  /-- The initial condition for `φ`. -/
  phi_initial : φ 0 =ᵐ[volume.restrict p.Ω] φ₀
  /-- The initial condition for `σ`. -/
  sigma_initial : σ 0 =ᵐ[volume.restrict p.Ω] σ₀
  /-- The flux of the `φ` equation is integrable. -/
  phi_flux : ∀ i, IntegrableOn (fun w : ℝ × E 3 => p.m (φ w.1 w.2) * Dμ i w.1 w.2)
    (Ioo 0 T ×ˢ p.Ω)
  /-- The flux of the `σ` equation is integrable. -/
  sigma_flux : ∀ i, IntegrableOn
    (fun w : ℝ × E 3 => p.n (φ w.1 w.2) * (Dσ i w.1 w.2 - p.χ * Dφ i w.1 w.2)) (Ioo 0 T ×ˢ p.Ω)
  /-- The source term is integrable. -/
  source_integrable : IntegrableOn (fun w : ℝ × E 3 => p.source (φ w.1) (σ w.1) w.2)
    (Ioo 0 T ×ˢ p.Ω)
  /-- The time-integrated weak form of the `φ` equation. -/
  phi_eq : ∀ t ∈ Icc 0 T, ∀ ζ : E 3 → ℝ, ContDiff ℝ ∞ ζ →
    ∫ x in p.Ω, φ t x * ζ x = (∫ x in p.Ω, φ₀ x * ζ x) -
      ∫ w in Ioo 0 t ×ˢ p.Ω, (p.m (φ w.1 w.2) * ∑ i, Dμ i w.1 w.2 * partialDeriv i ζ w.2 -
        p.source (φ w.1) (σ w.1) w.2 * ζ w.2)
  /-- The time-integrated weak form of the `σ` equation. -/
  sigma_eq : ∀ t ∈ Icc 0 T, ∀ ζ : E 3 → ℝ, ContDiff ℝ ∞ ζ →
    ∫ x in p.Ω, σ t x * ζ x = (∫ x in p.Ω, σ₀ x * ζ x) -
      ∫ w in Ioo 0 t ×ˢ p.Ω, (p.n (φ w.1 w.2) *
          ∑ i, (Dσ i w.1 w.2 - p.χ * Dφ i w.1 w.2) * partialDeriv i ζ w.2 +
        p.source (φ w.1) (σ w.1) w.2 * ζ w.2)

/-- **Norm bounds of a weak solution.** With `Q = (0, T) × Ω` and `μ t` the chemical potential
of `(φ t, σ t)`: `∫_Ω (φ t)² ≤ R` for every `t ∈ [0, T]`, and each of
`∫_Q (φ² + ∑ᵢ (Dφ i)²)`, `∫_Q (σ² + ∑ᵢ (Dσ i)²)` and `∫_Q (μ² + ∑ᵢ (Dμ i)²)` is at most `R`.

Source: S. Frigeri, K. F. Lam and E. Rocca, arXiv:1703.03553v1, Theorem 2.2 (the norms
`‖φᵢ‖_{L^∞(0,T;H)}`, `‖φᵢ‖_{L²(0,T;V)}`, `‖σᵢ‖_{L²(0,T;V)}` and `‖μᵢ‖_{L²(0,T;V)}`). -/
def NormsLE (T R : ℝ) (φ σ : ℝ → E 3 → ℝ) (Dφ Dσ Dμ : Fin 3 → ℝ → E 3 → ℝ) : Prop :=
  (∀ t ∈ Icc 0 T, ∫ x in p.Ω, φ t x ^ 2 ≤ R) ∧
    ∫ w in Ioo 0 T ×ˢ p.Ω, (φ w.1 w.2 ^ 2 + ∑ i, Dφ i w.1 w.2 ^ 2) ≤ R ∧
    ∫ w in Ioo 0 T ×ˢ p.Ω, (σ w.1 w.2 ^ 2 + ∑ i, Dσ i w.1 w.2 ^ 2) ≤ R ∧
    ∫ w in Ioo 0 T ×ˢ p.Ω,
      (p.chemicalPotential (φ w.1) (σ w.1) w.2 ^ 2 + ∑ i, Dμ i w.1 w.2 ^ 2) ≤ R

/-- **The nonlocal terms cancel on constants.** For every constant `c` and every `x`,
`a(x) c - (J ⋆ c)(x) = 0`, with `a(x) = ∫_Ω J(x - y) dy` and `(J ⋆ c)(x) = ∫_Ω J(x - y) c dy`.

Source: S. Frigeri, K. F. Lam and E. Rocca, arXiv:1703.03553v1, Section 1, the definitions of `a`
and `J ⋆ φ` after (1.2). -/
theorem kernelMass_mul_sub_kernelConv_const (c : ℝ) (x : E 3) :
    p.kernelMass x * c - p.kernelConv (fun _ => c) x = 0 := by
  simp [kernelMass, kernelConv, integral_mul_const]

/-- **Chemical potential of a homogeneous state.** For constants `c` and `d`, the chemical
potential of `φ ≡ c`, `σ ≡ d` is the constant `A Ψ'(c) - χ d`.

Source: S. Frigeri, K. F. Lam and E. Rocca, arXiv:1703.03553v1, equation (1.2b). -/
theorem chemicalPotential_const (c d : ℝ) :
    p.chemicalPotential (fun _ => c) (fun _ => d) = fun _ => p.A * deriv p.Ψ c - p.χ * d := by
  funext x
  have h := p.kernelMass_mul_sub_kernelConv_const c x
  simp only [chemicalPotential]
  linear_combination p.B * h

/-- **Free energy of a homogeneous state.** For constants `c` and `d`,
`E(c, d) = |Ω| (A Ψ(c) + d² / 2 + χ d (1 - c))`, where `|Ω|` is the Lebesgue measure of `Ω` as a
real number (`volume.real`).

Source: S. Frigeri, K. F. Lam and E. Rocca, arXiv:1703.03553v1, Theorem 2.1, equation (2.4). -/
theorem freeEnergy_const (c d : ℝ) :
    p.freeEnergy (fun _ => c) (fun _ => d) =
      volume.real p.Ω * (p.A * p.Ψ c + d ^ 2 / 2 + p.χ * d * (1 - c)) := by
  have h : ∀ x, p.A * p.Ψ c + p.B / 2 * p.kernelMass x * c ^ 2 -
      p.B / 2 * c * p.kernelConv (fun _ => c) x + d ^ 2 / 2 + p.χ * d * (1 - c) =
      p.A * p.Ψ c + d ^ 2 / 2 + p.χ * d * (1 - c) := by
    intro x
    linear_combination (p.B / 2 * c) * p.kernelMass_mul_sub_kernelConv_const c x
  simp only [freeEnergy, h, setIntegral_const, smul_eq_mul]

end Params

-- A smooth compactly supported function has partial derivatives with zero integral.
private theorem integral_partialDeriv_eq_zero {ψ : E 3 → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) (i : Fin 3) : ∫ x, partialDeriv i ψ x = 0 := by
  set v : E 3 := EuclideanSpace.single i (1 : ℝ)
  have hd : Continuous fun x => fderiv ℝ ψ x v :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdc : HasCompactSupport fun x => fderiv ℝ ψ x v :=
    (hc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : E 3 →L[ℝ] ℝ => L v) (by simp)
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : E 3 => (1 : ℝ)) (g := ψ) (v := v)
    (by simp) (by simpa using hd.integrable_of_hasCompactSupport hdc)
    (by simpa using hψ.continuous.integrable_of_hasCompactSupport hc)
    (fun x _ => differentiableAt_const _)
    (fun x _ => (hψ.differentiable (by simp)).differentiableAt)
  simpa [partialDeriv, v] using key

/-- **Constants have zero weak partial derivatives.** For every set `Ω ⊆ ℝ³`, coordinate `i` and
constant `c`, the zero function is a weak partial derivative `∂ᵢ` of `u ≡ c` on `Ω`:
`∫_Ω c ∂ᵢψ = 0` for every `ψ ∈ C_c^∞(Ω)`.

Source: S. Frigeri, K. F. Lam and E. Rocca, arXiv:1703.03553v1, Section 1, Notation
(`V = H¹(Ω)`). -/
theorem isWeakPartialDerivOn_const (Ω : Set (E 3)) (i : Fin 3) (c : ℝ) :
    IsWeakPartialDerivOn Ω i (fun _ => c) (fun _ => 0) := by
  intro ψ hψ
  obtain ⟨hs, hc, hsub⟩ := hψ
  have hzero : ∀ x, x ∉ Ω → c * partialDeriv i ψ x = 0 := by
    intro x hx
    have hx' : x ∉ tsupport ψ := fun h => hx (hsub h)
    have hev : ψ =ᶠ[𝓝 x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.mp hx'
    simp [partialDeriv, hev.fderiv_eq]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero, integral_const_mul,
    integral_partialDeriv_eq_zero hs hc i]
  simp

/-- **Constants have zero `L²` weak gradient.** If `Ω` has finite Lebesgue measure, then for
every constant `c` the zero functions form an `L²` weak gradient of `u ≡ c` on `Ω`.

Source: S. Frigeri, K. F. Lam and E. Rocca, arXiv:1703.03553v1, Section 1, Notation
(`V = H¹(Ω)`). -/
theorem isL2WeakGradientOn_const {Ω : Set (E 3)} (hΩ : volume Ω ≠ ⊤) (c : ℝ) :
    IsL2WeakGradientOn Ω (fun _ => c) (fun _ _ => 0) := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.2 hΩ⟩
  exact ⟨memLp_const c, fun i => ⟨memLp_const 0, isWeakPartialDerivOn_const Ω i c⟩⟩

/-- **The unit ball is a bounded connected `C²` domain.** The open unit ball `{x | ‖x‖ < 1}` of
`ℝ³` satisfies `IsBoundedC2Domain`, with defining function `g x = ‖x‖² - 1`.

Source: S. Frigeri, K. F. Lam and E. Rocca, arXiv:1703.03553v1, Section 1 (the bounded domain
`Ω ⊂ ℝ³` of the model (1.2)–(1.3)). -/
theorem isBoundedC2Domain_ball : IsBoundedC2Domain (Metric.ball (0 : E 3) 1) := by
  refine ⟨(convex_ball (0 : E 3) 1).isConnected (Metric.nonempty_ball.2 one_pos),
    Metric.isBounded_ball, fun x => ‖x‖ ^ 2 - 1, (contDiff_norm_sq ℝ).sub contDiff_const, ?_, ?_⟩
  · ext x
    simp only [Metric.mem_ball, dist_zero_right, mem_ofPred_eq]
    constructor
    · intro h
      nlinarith [norm_nonneg x]
    · intro h
      by_contra h1
      nlinarith [norm_nonneg x]
  · intro x hx h0
    have hd : HasFDerivAt (fun x : E 3 => ‖x‖ ^ 2 - 1) (2 • innerSL ℝ x) x :=
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const 1
    rw [hd.fderiv] at h0
    have h2 := congrArg (fun L : E 3 →L[ℝ] ℝ => L x) h0
    have h3 : x = 0 := by simpa using h2
    subst h3
    simp at hx

namespace Params

variable (p : Params)

/-- **Homogeneous steady states are weak solutions.** Let `Ω` have finite Lebesgue measure and let
`c` and `d` be constants with `P(c) (d + χ (1 - c) - (A Ψ'(c) - χ d)) = 0`, so that the source
term of `φ ≡ c`, `σ ≡ d` vanishes. Then for every `T`, the constant functions `φ ≡ c`, `σ ≡ d`
with zero gradients are a weak solution on `[0, T]` with initial data `φ₀ ≡ c`, `σ₀ ≡ d`.

Source: S. Frigeri, K. F. Lam and E. Rocca, arXiv:1703.03553v1, Definition 2.1 with the weak
formulation (2.2a)–(2.2b). -/
theorem isWeakSolution_const (hΩ : volume p.Ω ≠ ⊤) (T c d : ℝ)
    (hS : p.P c * (d + p.χ * (1 - c) - (p.A * deriv p.Ψ c - p.χ * d)) = 0) :
    p.IsWeakSolution T (fun _ => c) (fun _ => d) (fun _ _ => c) (fun _ _ => d)
      (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ _ => 0) := by
  have hQ : volume (Ioo 0 T ×ˢ p.Ω) ≠ ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top (by simp) hΩ
  have : IsFiniteMeasure (volume.restrict (Ioo 0 T ×ˢ p.Ω)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.2 hQ⟩
  have : IsFiniteMeasure (volume.restrict p.Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.2 hΩ⟩
  have hμ := p.chemicalPotential_const c d
  have hsrc : p.source (fun _ => c) (fun _ => d) = fun _ => 0 := by
    funext x
    simp only [source, hμ]
    exact hS
  have hconst : ∀ e : ℝ, IsL2H1 p.Ω T (fun _ _ => e) (fun _ _ _ => 0) := fun e =>
    ⟨memLp_const e, fun _ => memLp_const 0,
      ae_of_all _ fun _ => isL2WeakGradientOn_const hΩ e⟩
  have hwc : ∀ e : ℝ, IsWeaklyContinuousL2On p.Ω T (fun _ _ => e) := fun e =>
    ⟨fun _ _ => memLp_const e, ⟨∫ x in p.Ω, e ^ 2, by rintro _ ⟨t, -, rfl⟩; exact le_rfl⟩,
      fun _ _ => continuousOn_const⟩
  refine ⟨hconst c, hconst d, ?_, hwc c, hwc d, Filter.EventuallyEq.rfl,
    Filter.EventuallyEq.rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hμ]
    exact hconst _
  · intro i
    simp
  · intro i
    simp
  · simp [hsrc]
  · intro t _ ζ _
    simp [hsrc]
  · intro t _ ζ _
    simp [hsrc]

/-- **Homogeneous steady states dissipate no energy.** Let `c` and `d` be constants with
`P(c) (d + χ (1 - c) - (A Ψ'(c) - χ d)) = 0`. Then the dissipation density of `φ ≡ c`, `σ ≡ d`
with zero gradients vanishes at every point of space-time.

Source: S. Frigeri, K. F. Lam and E. Rocca, arXiv:1703.03553v1, Theorem 2.1, the integrands of
(2.3). -/
theorem dissipation_const (c d : ℝ)
    (hS : p.P c * (d + p.χ * (1 - c) - (p.A * deriv p.Ψ c - p.χ * d)) = 0) (w : ℝ × E 3) :
    p.dissipation (fun _ _ => c) (fun _ _ => d) (fun _ _ _ => 0) (fun _ _ _ => 0)
      (fun _ _ _ => 0) w = 0 := by
  have hμ := p.chemicalPotential_const c d
  simp only [dissipation, hμ]
  have : p.P c * (d + p.χ * (1 - c) - (p.A * deriv p.Ψ c - p.χ * d)) ^ 2 = 0 := by
    rw [sq, ← mul_assoc, hS, zero_mul]
  simpa using this

end Params

end Domains.Biology.CancerGenomics.NonlocalCahnHilliardNutrient
