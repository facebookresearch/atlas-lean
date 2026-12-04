/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import MathlibExt.Analysis.PDE.PoissonDirichlet

/-!
# Weak solutions of the Cahn–Hilliard–Darcy tumour model with chemotaxis

H. Garcke and K. F. Lam model a mixture of tumour and healthy cells in a bounded domain
`Ω ⊆ ℝᵈ` by the order parameter `φ`, the chemical potential `μ`, the nutrient concentration `σ`,
the volume-averaged velocity `v` and the pressure `p` (system (1.1) of arXiv:1608.08758v2):

* `div v = Γ_v`, `v = -K (∇p - (μ + χ σ) ∇φ)`,
* `∂ₜφ + div (φ v) = div (m(φ) ∇μ) + Γ_φ`, `μ = A Ψ'(φ) - B Δφ - χ σ`,
* `∂ₜσ + div (σ v) = div (n(φ) (D ∇σ - χ ∇φ)) - 𝒮`,

with `∂ₙφ = ∂ₙμ = 0`, `v · n = ∂ₙp = 0` and `n(φ) D ∂ₙσ = b (σ_∞ - σ)` on `∂Ω`, and
`φ(0) = φ₀`, `σ(0) = σ₀` (conditions (1.2a)–(1.2d)). The source terms are
`Γ_φ = Λ_φ(φ, σ) - Θ_φ(φ, σ) μ` and `𝒮 = Λ_S(φ, σ) - Θ_S(φ, σ) μ`.

The module encodes the weak formulation of the source's Definition 2.1. Sobolev and Bochner
classes are carried by explicit witnesses: weak derivatives indexed by multi-indices, the trace of
the nutrient on `∂Ω`, and the time derivatives as functions of the test function. Every weak
derivative predicate requires local integrability of the function and of its witness, every
Sobolev witness lies in the relevant `Lᵖ` space, and the time-derivative predicate requires the
initial datum in `L²(Ω)`, so that no Lebesgue integral in a weak identity is the junk value `0`
of a non-integrable integrand.

## Main definitions

* `HasBoundaryOfClass`, `IsBoundedC3Domain`: domains with `Cᵏ` boundary.
* `surfaceMeasure`: the normalized `(d - 1)`-dimensional Hausdorff measure on `∂Ω`.
* `IsWeakDerivOn`, `IsSobolevWitness`, `IsBochnerSobolev`: weak derivatives, `W^{k,p}(Ω)` and
  `L^s(0, T; W^{k,p}(Ω))`.
* `IsTraceOn`: the boundary trace of a `W^{1,p}(Ω)` function.
* `IsWeakTimeDerivDual`: a weak time derivative in `L^s(0, T; (W^{1,ℓ}(Ω))*)` with initial value.
* `Model`, `CoefficientAssumptions`, `DataAssumptions`: the data and Assumption 2.1.
* `WeakSolution`, `RegularWeakSolution`, `RegularWeakSolution.normSum`: Definition 2.1, the
  regularity (2.13) and the left-hand side of the estimate (2.14).

## References

* H. Garcke and K. F. Lam, *Global weak solutions and asymptotic limits of a Cahn–Hilliard–Darcy
  system modelling tumour growth*, arXiv:1608.08758v2 (2016), https://arxiv.org/abs/1608.08758:
  system (1.1), conditions (1.2a)–(1.2d), Assumption 2.1 with (2.1)–(2.8), Definition 2.1 with
  (2.12a)–(2.12e), Theorem 2.1 with (2.13) and (2.14).
* L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS Graduate Studies in Mathematics 19
  (2010): Appendix C.1 (`Cᵏ` boundaries), §5.5, Theorem 1 (traces).
* L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, revised ed.,
  CRC Press (2015), §2.1 (normalized Hausdorff measure).
-/

@[expose] public section

namespace Domains.Biology.CancerGenomics.CahnHilliardDarcyChemotaxis

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem
  (E partialDeriv mixedDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)

variable {d : ℕ}

/-! ### Domains and the boundary measure -/

/-- **Domain with `Cᵏ` boundary.** An open set `Ω ⊆ ℝᵈ` has `Cᵏ` boundary when every boundary
point `x` has a ball `B(x, r)`, `r > 0`, a unit vector `ν` and a function `g : ℝᵈ → ℝ` that is
`Cᵏ` on `B(x, r)` and constant along `ν` (`g (y + s ν) = g y`), such that
`Ω ∩ B(x, r) = {y ∈ B(x, r) : ⟪y, ν⟫ < g y}`: near `x`, `Ω` is the side `⟪y, ν⟫ < g y` of the
graph of a `Cᵏ` function over the hyperplane `ν^⊥`.

Source: L. C. Evans, *Partial Differential Equations*, 2nd ed. (2010), Appendix C.1, where the
coordinates are reoriented so that the graph is over the first `d - 1` axes (`Ω` lies on the side
`x_d > γ(x₁, …, x_{d-1})`, that is, `ν = -e_d` and `g = -γ` here); H. Garcke and K. F. Lam,
arXiv:1608.08758v2, Theorems 2.1 and 2.2 (`C³`-boundary). -/
def HasBoundaryOfClass (k : ℕ) (Ω : Set (E d)) : Prop :=
  IsOpen Ω ∧ ∀ x ∈ frontier Ω, ∃ r > 0, ∃ ν : E d, ‖ν‖ = 1 ∧ ∃ g : E d → ℝ,
    ContDiffOn ℝ k g (Metric.ball x r) ∧ (∀ (y : E d) (s : ℝ), g (y + s • ν) = g y) ∧
      Ω ∩ Metric.ball x r = {y ∈ Metric.ball x r | ⟪y, ν⟫ < g y}

/-- **Bounded domain with `C³` boundary.** `Ω ⊆ ℝᵈ` is connected (a domain: open, as
`HasBoundaryOfClass` requires, connected and nonempty), bounded, and has `C³` boundary in the
sense of `HasBoundaryOfClass 3`.

Source: H. Garcke and K. F. Lam, arXiv:1608.08758v2, Theorems 2.1 and 2.2 ("a bounded domain with
`C³`-boundary"). -/
def IsBoundedC3Domain (Ω : Set (E d)) : Prop :=
  IsConnected Ω ∧ Bornology.IsBounded Ω ∧ HasBoundaryOfClass 3 Ω

/-- **Surface measure of `∂Ω`.** The `(d - 1)`-dimensional Hausdorff measure restricted to the
boundary `∂Ω = frontier Ω`, normalized as `ℋ^{d-1} = (ω_{d-1} / 2^{d-1}) μH[d - 1]`, where
`μH[s]` is Mathlib's unnormalized Hausdorff measure (covers weighted by `diam ^ s`) and
`ω_{d-1}` is the Lebesgue volume of the unit ball of `ℝ^{d-1}`. For `d = 0` the exponent `d - 1`
is the natural-number difference `0`.

Source: H. Garcke and K. F. Lam, arXiv:1608.08758v2, §1, Notation (`ℋ^{d-1}` on `∂Ω`, used in
(2.12c)); L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*,
revised ed. (2015), §2.1 (the normalization). -/
noncomputable def surfaceMeasure (Ω : Set (E d)) : Measure (E d) :=
  (volume (Metric.ball (0 : E (d - 1)) 1) / 2 ^ (d - 1)) •
    (Measure.hausdorffMeasure ((d - 1 : ℕ) : ℝ)).restrict (frontier Ω)

/-! ### Weak derivatives and Sobolev classes -/

/-- **Multi-indices of order at most `k`.** The finite set of `α : Fin d → ℕ` with
`α 0 + ⋯ + α (d - 1) ≤ k`.

Source: L. C. Evans, *Partial Differential Equations*, 2nd ed. (2010), Appendix A.3
(multi-index notation). -/
def multiIndices (d k : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d => Finset.range (k + 1)).filter fun α => ∑ i, α i ≤ k

/-- **Weak multi-index derivative on an open set.** For a multi-index `α`, `g` is the weak
derivative `D^α u` of `u` on `Ω` when `u` and `g` are locally integrable on `Ω` and
`∫_Ω u D^α ψ = (-1)^{|α|} ∫_Ω g ψ` for every test function `ψ ∈ C_c^∞(Ω)`, where `D^α ψ` is the
classical mixed partial derivative `mixedDeriv α ψ` and `|α| = α 0 + ⋯ + α (d - 1)`.

Source: L. C. Evans, *Partial Differential Equations*, 2nd ed. (2010), §5.2.1, Definition
(weak derivative of `u, v ∈ L¹_loc(U)`). -/
def IsWeakDerivOn (Ω : Set (E d)) (α : Fin d → ℕ) (u g : E d → ℝ) : Prop :=
  LocallyIntegrableOn u Ω ∧ LocallyIntegrableOn g Ω ∧
    ∀ ψ : E d → ℝ, IsTestFunctionOn Ω ψ →
      ∫ x in Ω, u x * mixedDeriv α ψ x = (-1) ^ (∑ i, α i) * ∫ x in Ω, g x * ψ x

/-- **`W^{k,p}(Ω)` with derivative witnesses.** `u ∈ Lᵖ(Ω)` and, for every multi-index `α` of
order at most `k`, `D α ∈ Lᵖ(Ω)` is the weak derivative `D^α u` on `Ω` (`IsWeakDerivOn`).
`H^k(Ω)` is the case `p = 2`.

Source: L. C. Evans, *Partial Differential Equations*, 2nd ed. (2010), §5.2.2, Definition
(the Sobolev space `W^{k,p}(U)`). -/
def IsSobolevWitness (k : ℕ) (p : ℝ≥0∞) (Ω : Set (E d)) (u : E d → ℝ)
    (D : (Fin d → ℕ) → E d → ℝ) : Prop :=
  MemLp u p (volume.restrict Ω) ∧
    ∀ α : Fin d → ℕ, ∑ i, α i ≤ k →
      MemLp (D α) p (volume.restrict Ω) ∧ IsWeakDerivOn Ω α u (D α)

/-- **`W^{k,p}(Ω)` norm of a witness family.** The sum `∑_{|α| ≤ k} ‖D α‖_{Lᵖ(Ω)}` over the
multi-indices of order at most `k`, with values in `ℝ≥0∞`.

Source: L. C. Evans, *Partial Differential Equations*, 2nd ed. (2010), §5.2.2, Definition
(Evans uses the norm `(∑_{|α| ≤ k} ‖D^α u‖_{Lᵖ}^p)^{1/p}` for `1 ≤ p < ∞`). -/
noncomputable def sobolevNorm (k : ℕ) (p : ℝ≥0∞) (Ω : Set (E d))
    (D : (Fin d → ℕ) → E d → ℝ) : ℝ≥0∞ :=
  ∑ α ∈ multiIndices d k, eLpNorm (D α) p (volume.restrict Ω)

/-- **`L^s(0, T; W^{k,p}(Ω))` with derivative witnesses.** On `Q = (0, T) × Ω`, the function
`u(t, x)` and each witness `D α (t, x)` with `|α| ≤ k` are almost everywhere strongly measurable
for the product Lebesgue measure; for almost every `t ∈ (0, T)` the slice witnesses
`α ↦ D α t` are a `W^{k,p}(Ω)` witness family of `u t` (`IsSobolevWitness`); and
`t ↦ sobolevNorm k p Ω (D · t)` lies in `L^s(0, T)`. The case `k = 0` is
`L^s(0, T; Lᵖ(Ω))`, and `s = ⊤` gives an essential supremum in time.

Source: L. C. Evans, *Partial Differential Equations*, 2nd ed. (2010), §5.9.2 (the spaces
`L^p(0, T; X)`); H. Garcke and K. F. Lam, arXiv:1608.08758v2, §1, Notation. -/
def IsBochnerSobolev (k : ℕ) (p s : ℝ≥0∞) (Ω : Set (E d)) (T : ℝ) (u : ℝ → E d → ℝ)
    (D : (Fin d → ℕ) → ℝ → E d → ℝ) : Prop :=
  AEStronglyMeasurable (Function.uncurry u) (volume.restrict (Ioo 0 T ×ˢ Ω)) ∧
    (∀ α : Fin d → ℕ, ∑ i, α i ≤ k →
      AEStronglyMeasurable (Function.uncurry (D α)) (volume.restrict (Ioo 0 T ×ˢ Ω))) ∧
    (∀ᵐ t ∂(volume.restrict (Ioo 0 T)), IsSobolevWitness k p Ω (u t) fun α => D α t) ∧
    eLpNorm (fun t => sobolevNorm k p Ω fun α => D α t) s (volume.restrict (Ioo 0 T)) < ⊤

/-- **`L^s(0, T; W^{k,p}(Ω))` norm of a witness family.** The `L^s(0, T)` norm of
`t ↦ sobolevNorm k p Ω (D · t)`, with values in `ℝ≥0∞`.

Source: L. C. Evans, *Partial Differential Equations*, 2nd ed. (2010), §5.9.2 (the norm of
`L^p(0, T; X)`). -/
noncomputable def bochnerSobolevNorm (k : ℕ) (p s : ℝ≥0∞) (Ω : Set (E d)) (T : ℝ)
    (D : (Fin d → ℕ) → ℝ → E d → ℝ) : ℝ≥0∞ :=
  eLpNorm (fun t => sobolevNorm k p Ω fun α => D α t) s (volume.restrict (Ioo 0 T))

/-- **Boundary trace of a `W^{1,p}(Ω)` function.** For `u ∈ W^{1,p}(Ω)` with first weak
derivatives `D (Pi.single i 1)`, the function `g` on `∂Ω` is its trace when `g ∈ Lᵖ(∂Ω)` for
`surfaceMeasure Ω` and there are `ψⱼ ∈ C_c^∞(ℝᵈ)` with `ψⱼ → u` and `∂ᵢψⱼ → D (Pi.single i 1)`
in `Lᵖ(Ω)` for every `i`, and `ψⱼ → g` in `Lᵖ(∂Ω)`: `g` is the limit of the boundary
restrictions of smooth approximants.

Source: L. C. Evans, *Partial Differential Equations*, 2nd ed. (2010), §5.5, Theorem 1 and its
proof (the trace operator is the continuous extension of `u ↦ u|_{∂U}` from smooth functions). -/
def IsTraceOn (p : ℝ≥0∞) (Ω : Set (E d)) (u : E d → ℝ) (D : (Fin d → ℕ) → E d → ℝ)
    (g : E d → ℝ) : Prop :=
  MemLp g p (surfaceMeasure Ω) ∧
    ∃ ψ : ℕ → E d → ℝ, (∀ j, ContDiff ℝ ∞ (ψ j) ∧ HasCompactSupport (ψ j)) ∧
      Tendsto (fun j => eLpNorm (ψ j - u) p (volume.restrict Ω)) atTop (𝓝 0) ∧
      (∀ i : Fin d, Tendsto (fun j => eLpNorm (partialDeriv i (ψ j) - D (Pi.single i 1)) p
        (volume.restrict Ω)) atTop (𝓝 0)) ∧
      Tendsto (fun j => eLpNorm (ψ j - g) p (surfaceMeasure Ω)) atTop (𝓝 0)

/-! ### Dual norms and weak time derivatives -/

/-- **Norm in the dual of `W^{1,ℓ}(Ω)`.** For a functional `L ζ D` of a test function `ζ` and its
derivative witnesses `D`, the supremum of `‖L ζ D‖ₑ` over the `W^{1,ℓ}(Ω)` witness families
`(ζ, D)` (`IsSobolevWitness 1 ℓ`) with `sobolevNorm 1 ℓ Ω D ≤ 1`, with values in `ℝ≥0∞`.

Source: H. Garcke and K. F. Lam, arXiv:1608.08758v2, §1, Notation (the dual space `X*` of a
Banach space `X` and its pairing). -/
noncomputable def dualNorm (ℓ : ℝ≥0∞) (Ω : Set (E d))
    (L : (E d → ℝ) → ((Fin d → ℕ) → E d → ℝ) → ℝ) : ℝ≥0∞ :=
  ⨆ (ζ : E d → ℝ) (D : (Fin d → ℕ) → E d → ℝ) (_ : IsSobolevWitness 1 ℓ Ω ζ D)
    (_ : sobolevNorm 1 ℓ Ω D ≤ 1), ‖L ζ D‖ₑ

/-- **Weak time derivative in `L^s(0, T; (W^{1,ℓ}(Ω))*)` with initial value.** For
`u : (0, T) × Ω → ℝ`, an initial datum `u₀` and a pairing `ut t ζ` (the value of `∂ₜu(t)` on
`ζ`):

* `u₀ ∈ L²(Ω)`; `u` is almost everywhere strongly measurable on `Q = (0, T) × Ω`, `u t ∈ L²(Ω)`
  for almost every `t`, and `t ↦ ‖u t‖_{L²(Ω)}` lies in `L¹(0, T)`;
* for every `W^{1,ℓ}(Ω)` witness family `(ζ, D)`, `t ↦ ut t ζ` is almost everywhere strongly
  measurable on `(0, T)`, and `t ↦ dualNorm ℓ Ω (ut t)` lies in `L^s(0, T)`;
* for every such `ζ` and every `θ ∈ C_c^∞(ℝ)` with `tsupport θ ⊆ (-∞, T)`,
  `-∫₀ᵀ θ'(t) ∫_Ω u(t) ζ dt - θ(0) ∫_Ω u₀ ζ = ∫₀ᵀ θ(t) ut t ζ dt`.

The test functions `θ` need not vanish at `0`.

Source: H. Garcke and K. F. Lam, arXiv:1608.08758v2, Definition 2.1
(`∂ₜφ ∈ L^{8/5}(0, T; (H¹)*)`, `∂ₜσ ∈ L^{5/4}(0, T; (W^{1,5})*)`, `φ(0) = φ₀` and
`⟨σ(0), ζ⟩ = ⟨σ₀, ζ⟩` for `ζ ∈ H¹`); L. C. Evans, *Partial Differential Equations*, 2nd ed.
(2010), §5.9.2 (weak time derivatives of `L^p(0, T; X)` functions). -/
def IsWeakTimeDerivDual (ℓ s : ℝ≥0∞) (Ω : Set (E d)) (T : ℝ) (u : ℝ → E d → ℝ)
    (u₀ : E d → ℝ) (ut : ℝ → (E d → ℝ) → ℝ) : Prop :=
  MemLp u₀ 2 (volume.restrict Ω) ∧
    AEStronglyMeasurable (Function.uncurry u) (volume.restrict (Ioo 0 T ×ˢ Ω)) ∧
    (∀ᵐ t ∂(volume.restrict (Ioo 0 T)), MemLp (u t) 2 (volume.restrict Ω)) ∧
    eLpNorm (fun t => eLpNorm (u t) 2 (volume.restrict Ω)) 1 (volume.restrict (Ioo 0 T)) < ⊤ ∧
    (∀ (ζ : E d → ℝ) (D : (Fin d → ℕ) → E d → ℝ), IsSobolevWitness 1 ℓ Ω ζ D →
      AEStronglyMeasurable (fun t => ut t ζ) (volume.restrict (Ioo 0 T))) ∧
    eLpNorm (fun t => dualNorm ℓ Ω fun ζ _ => ut t ζ) s (volume.restrict (Ioo 0 T)) < ⊤ ∧
    ∀ (ζ : E d → ℝ) (D : (Fin d → ℕ) → E d → ℝ), IsSobolevWitness 1 ℓ Ω ζ D →
      ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ Iio T →
        -(∫ t in Ioo 0 T, deriv θ t * ∫ x in Ω, u t x * ζ x) -
            θ 0 * (∫ x in Ω, u₀ x * ζ x) =
          ∫ t in Ioo 0 T, θ t * ut t ζ

/-! ### The model and its assumptions -/

/-- **Data of the Cahn–Hilliard–Darcy tumour model.** The constants `A`, `B` (interface
thickness and surface tension) and `D` (nutrient diffusivity); the mobilities `m`, `n`; the
potential `Ψ`; the source-term coefficients `Λ_φ`, `Θ_φ`, `Λ_S`, `Θ_S : ℝ² → ℝ` (arguments
`(φ, σ)`); the prescribed mass source `Γ_v(t, x)`; the boundary nutrient supply `σ_∞(t, x)`,
read on `∂Ω`; and the initial data `φ₀`, `σ₀`. The permeability `K`, the chemotaxis coefficient
`χ` and the boundary exchange constant `b` are passed separately.

Source: H. Garcke and K. F. Lam, arXiv:1608.08758v2, system (1.1), conditions (1.2a)–(1.2d)
and Assumption 2.1. -/
structure Model (d : ℕ) where
  -- The coefficient `A` of `Ψ'(φ)` in the chemical potential.
  A : ℝ
  -- The coefficient `B` of `-Δφ` in the chemical potential.
  B : ℝ
  -- The nutrient diffusivity `D`.
  D : ℝ
  -- The mobility `m` of `φ`.
  m : ℝ → ℝ
  -- The mobility `n` of `σ`.
  n : ℝ → ℝ
  -- The potential `Ψ`.
  Ψ : ℝ → ℝ
  -- The coefficient `Λ_φ(φ, σ)` of the source term `Γ_φ`.
  Λφ : ℝ → ℝ → ℝ
  -- The coefficient `Θ_φ(φ, σ)` of `-μ` in `Γ_φ`.
  Θφ : ℝ → ℝ → ℝ
  -- The coefficient `Λ_S(φ, σ)` of the consumption term `𝒮`.
  ΛS : ℝ → ℝ → ℝ
  -- The coefficient `Θ_S(φ, σ)` of `-μ` in `𝒮`.
  ΘS : ℝ → ℝ → ℝ
  -- The prescribed source `Γ_v(t, x)` of `div v`.
  Γv : ℝ → E d → ℝ
  -- The boundary nutrient supply `σ_∞(t, x)`, read on `∂Ω`.
  σInfty : ℝ → E d → ℝ
  -- The initial order parameter `φ₀`.
  φ₀ : E d → ℝ
  -- The initial nutrient concentration `σ₀`.
  σ₀ : E d → ℝ

namespace Model

/-- **Proliferation source term of the tumour model.** `Γ_φ(φ, μ, σ) = Λ_φ(φ, σ) - Θ_φ(φ, σ) μ`.

Source: H. Garcke and K. F. Lam, arXiv:1608.08758v2, Assumption 2.1 (A3), (2.1). -/
def Γφ (M : Model d) (φ μ σ : ℝ) : ℝ := M.Λφ φ σ - M.Θφ φ σ * μ

/-- **Nutrient consumption term of the tumour model.** `𝒮(φ, μ, σ) = Λ_S(φ, σ) - Θ_S(φ, σ) μ`.

Source: H. Garcke and K. F. Lam, arXiv:1608.08758v2, Assumption 2.1 (A3), (2.1). -/
def S (M : Model d) (φ μ σ : ℝ) : ℝ := M.ΛS φ σ - M.ΘS φ σ * μ

end Model

/-- **Assumptions on the coefficients (Assumption 2.1 (A1), (A2), (A3), (A5)).** For a
chemotaxis coefficient `χ`:

* (A1) `A, B, D, χ > 0`;
* (A2) `m`, `n` are continuous with `m₀ ≤ m ≤ m₁` and `n₀ ≤ n ≤ n₁` for positive constants;
* (A3) `Λ_φ`, `Θ_φ`, `Λ_S`, `Θ_S` are continuous on `ℝ²`, and for a constant `R₀ > 0`,
  `0 ≤ Θ_φ`, `|Θ_φ|, |Θ_S| ≤ R₀` and `|Λ_φ(φ, σ)|, |Λ_S(φ, σ)| ≤ R₀ (1 + |φ| + |σ|)`;
* (A5) `Ψ` is `C²` and nonnegative with `Ψ(t) ≥ R₁ t² - R₂` for constants `R₁, R₂ > 0`,
  `A > 2 χ² / (D R₁)`, and either (1) `Ψ(t) ≤ R₃ (1 + t²)`, `|Ψ'(t)| ≤ R₄ (1 + |t|)` and
  `|Ψ''(t)| ≤ R₄` for constants `R₃, R₄ > 0`, or (2) `Θ_φ ≥ R₅` and
  `|Ψ''(t)| ≤ R₆ (1 + |t|^q)` for constants `R₅, R₆ > 0` and some `q ∈ [0, 4)`.

Here `Ψ'` and `Ψ''` are `deriv M.Ψ` and `deriv (deriv M.Ψ)`.

Source: H. Garcke and K. F. Lam, arXiv:1608.08758v2, Assumption 2.1 (A1)–(A3), (A5), with
(2.1), (2.2) and (2.4)–(2.8). -/
def CoefficientAssumptions (M : Model d) (χ : ℝ) : Prop :=
  0 < M.A ∧ 0 < M.B ∧ 0 < M.D ∧ 0 < χ ∧
    Continuous M.m ∧ Continuous M.n ∧
    (∃ m₀ m₁ n₀ n₁ : ℝ, 0 < m₀ ∧ 0 < m₁ ∧ 0 < n₀ ∧ 0 < n₁ ∧
      ∀ t, m₀ ≤ M.m t ∧ M.m t ≤ m₁ ∧ n₀ ≤ M.n t ∧ M.n t ≤ n₁) ∧
    Continuous (Function.uncurry M.Λφ) ∧ Continuous (Function.uncurry M.Θφ) ∧
    Continuous (Function.uncurry M.ΛS) ∧ Continuous (Function.uncurry M.ΘS) ∧
    ContDiff ℝ 2 M.Ψ ∧ (∀ t, 0 ≤ M.Ψ t) ∧
    ∃ R₀ R₁ R₂ : ℝ, 0 < R₀ ∧ 0 < R₁ ∧ 0 < R₂ ∧
      (∀ φ σ, 0 ≤ M.Θφ φ σ ∧ |M.Θφ φ σ| ≤ R₀ ∧ |M.ΘS φ σ| ≤ R₀ ∧
        |M.Λφ φ σ| ≤ R₀ * (1 + |φ| + |σ|) ∧ |M.ΛS φ σ| ≤ R₀ * (1 + |φ| + |σ|)) ∧
      (∀ t, R₁ * t ^ 2 - R₂ ≤ M.Ψ t) ∧
      2 * χ ^ 2 / (M.D * R₁) < M.A ∧
      ((∃ R₃ R₄ : ℝ, 0 < R₃ ∧ 0 < R₄ ∧ ∀ t, M.Ψ t ≤ R₃ * (1 + t ^ 2) ∧
          |deriv M.Ψ t| ≤ R₄ * (1 + |t|) ∧ |deriv (deriv M.Ψ) t| ≤ R₄) ∨
        (∃ R₅ R₆ q : ℝ, 0 < R₅ ∧ 0 < R₆ ∧ 0 ≤ q ∧ q < 4 ∧ (∀ φ σ, R₅ ≤ M.Θφ φ σ) ∧
          ∀ t, |deriv (deriv M.Ψ) t| ≤ R₆ * (1 + |t| ^ q)))

/-- **Assumptions on the data (Assumption 2.1 (A4), (A6)).** On a domain `Ω` and a horizon `T`:

* (A4) `Γ_v ∈ L⁴(0, T; L²₀(Ω))`: `Γ_v` is almost everywhere strongly measurable on
  `(0, T) × Ω`, for almost every `t` the slice `Γ_v t` lies in `L²(Ω)` with `∫_Ω Γ_v t = 0`,
  and `t ↦ ‖Γ_v t‖_{L²(Ω)}` lies in `L⁴(0, T)`;
* (A6) `σ_∞ ∈ L²(0, T; L²(∂Ω))`: `(t, x) ↦ σ_∞(t, x)` is Borel measurable and
  `t ↦ ‖σ_∞ t‖_{L²(∂Ω)}` (for `surfaceMeasure Ω`) lies in `L²(0, T)`; `σ₀ ∈ L²(Ω)`; and
  `φ₀ ∈ H¹(Ω)`, given by a witness family.

Source: H. Garcke and K. F. Lam, arXiv:1608.08758v2, Assumption 2.1 (A4), (A6). -/
def DataAssumptions (M : Model d) (Ω : Set (E d)) (T : ℝ) : Prop :=
  AEStronglyMeasurable (Function.uncurry M.Γv) (volume.restrict (Ioo 0 T ×ˢ Ω)) ∧
    (∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      MemLp (M.Γv t) 2 (volume.restrict Ω) ∧ ∫ x in Ω, M.Γv t x = 0) ∧
    eLpNorm (fun t => eLpNorm (M.Γv t) 2 (volume.restrict Ω)) 4 (volume.restrict (Ioo 0 T)) < ⊤ ∧
    Measurable (Function.uncurry M.σInfty) ∧
    eLpNorm (fun t => eLpNorm (M.σInfty t) 2 (surfaceMeasure Ω)) 2
      (volume.restrict (Ioo 0 T)) < ⊤ ∧
    MemLp M.σ₀ 2 (volume.restrict Ω) ∧
    ∃ D₀ : (Fin d → ℕ) → E d → ℝ, IsSobolevWitness 1 2 Ω M.φ₀ D₀

/-! ### Weak solutions -/

/-- **Weak solution of the Cahn–Hilliard–Darcy system (Definition 2.1).** For the data `M`,
permeability `K`, chemotaxis coefficient `χ`, boundary constant `b`, domain `Ω`, horizon `T` and
exponents `sφ`, `ℓ`, `sσ`, `kp`, a weak solution `(φ, μ, σ, v, p)` (with velocity components
`v i`) carries derivative witnesses `Dφ`, `Dμ`, `Dσ`, `Dp`, the nutrient trace `trσ` on `∂Ω`, and
the time-derivative pairings `φt`, `σt`, with:

* `φ ∈ L^∞(0, T; H¹) ∩ L²(0, T; H³)` and `∂ₜφ ∈ L^{sφ}(0, T; (H¹)*)` with `φ(0) = φ₀`;
* `σ ∈ L^∞(0, T; L²) ∩ L²(0, T; H¹)` and `∂ₜσ ∈ L^{sσ}(0, T; (W^{1,ℓ})*)` with `σ(0) = σ₀`
  tested against `W^{1,ℓ}`; `trσ` is Borel measurable and is the trace of `σ t` for almost
  every `t`;
* `μ ∈ L²(0, T; H¹)`, `p ∈ L^{kp}(0, T; H¹)` with `∫_Ω p(t) = 0`, and each
  `v i ∈ L²(0, T; L²)`.

For almost every `t` and every `ζ ∈ H¹` (witness `Dζ`), `ϕ ∈ W^{1,ℓ}` (witness `Dϕ`, trace
`g`) and `w ∈ L²(Ω)ᵈ`, with `∂ᵢ` read from the witnesses:

* `⟨∂ₜφ, ζ⟩ = ∫_Ω -m(φ) ∇μ · ∇ζ + Γ_φ(φ, μ, σ) ζ + φ v · ∇ζ`;
* `∫_Ω μ ζ = ∫_Ω A Ψ'(φ) ζ + B ∇φ · ∇ζ - χ σ ζ`;
* `⟨∂ₜσ, ϕ⟩ = ∫_Ω -n(φ) (D ∇σ - χ ∇φ) · ∇ϕ - 𝒮(φ, μ, σ) ϕ + σ v · ∇ϕ` plus the boundary
  term `∫_{∂Ω} b (σ_∞ - trσ) g dℋ^{d-1}`;
* `∫_Ω ∇p · ∇ζ = ∫_Ω K⁻¹ Γ_v ζ + (μ + χ σ) ∇φ · ∇ζ`;
* `∫_Ω v · w = ∫_Ω -K (∇p - (μ + χ σ) ∇φ) · w`.

Definition 2.1 is the case `d = 3`, `sφ = 8/5`, `ℓ = 5`, `sσ = 5/4`, `kp = 8/5`. In the pressure
equation `K⁻¹` is Lean's `1 / K`, which is `0` at `K = 0`.

Source: H. Garcke and K. F. Lam, arXiv:1608.08758v2, Definition 2.1, (2.12a)–(2.12e). -/
structure WeakSolution (M : Model d) (K χ b : ℝ) (Ω : Set (E d)) (T : ℝ) (sφ ℓ sσ kp : ℝ≥0∞)
    (φ μ σ p : ℝ → E d → ℝ) (v : Fin d → ℝ → E d → ℝ) where
  -- Weak spatial derivatives `D^α φ(t)`.
  Dφ : (Fin d → ℕ) → ℝ → E d → ℝ
  -- Weak spatial derivatives `D^α μ(t)`.
  Dμ : (Fin d → ℕ) → ℝ → E d → ℝ
  -- Weak spatial derivatives `D^α σ(t)`.
  Dσ : (Fin d → ℕ) → ℝ → E d → ℝ
  -- Weak spatial derivatives `D^α p(t)`.
  Dp : (Fin d → ℕ) → ℝ → E d → ℝ
  -- The trace of `σ(t)` on `∂Ω`.
  trσ : ℝ → E d → ℝ
  -- The pairing `⟨∂ₜφ(t), ζ⟩`.
  φt : ℝ → (E d → ℝ) → ℝ
  -- The pairing `⟨∂ₜσ(t), ϕ⟩`.
  σt : ℝ → (E d → ℝ) → ℝ
  φ_linfty_h1 : IsBochnerSobolev 1 2 ⊤ Ω T φ Dφ
  φ_l2_h3 : IsBochnerSobolev 3 2 2 Ω T φ Dφ
  φ_time : IsWeakTimeDerivDual 2 sφ Ω T φ M.φ₀ φt
  σ_linfty_l2 : IsBochnerSobolev 0 2 ⊤ Ω T σ Dσ
  σ_l2_h1 : IsBochnerSobolev 1 2 2 Ω T σ Dσ
  σ_time : IsWeakTimeDerivDual ℓ sσ Ω T σ M.σ₀ σt
  trσ_measurable : Measurable (Function.uncurry trσ)
  σ_trace : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), IsTraceOn 2 Ω (σ t) (fun α => Dσ α t) (trσ t)
  μ_l2_h1 : IsBochnerSobolev 1 2 2 Ω T μ Dμ
  p_h1 : IsBochnerSobolev 1 2 kp Ω T p Dp
  p_mean : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∫ x in Ω, p t x = 0
  v_l2 : ∀ i, AEStronglyMeasurable (Function.uncurry (v i)) (volume.restrict (Ioo 0 T ×ˢ Ω)) ∧
    eLpNorm (fun t => eLpNorm (v i t) 2 (volume.restrict Ω)) 2 (volume.restrict (Ioo 0 T)) < ⊤
  eq_φ : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ (ζ : E d → ℝ) (Dζ : (Fin d → ℕ) → E d → ℝ),
    IsSobolevWitness 1 2 Ω ζ Dζ →
      φt t ζ = ∫ x in Ω, (-(M.m (φ t x) *
          ∑ i, Dμ (Pi.single i 1) t x * Dζ (Pi.single i 1) x) +
        M.Γφ (φ t x) (μ t x) (σ t x) * ζ x +
        φ t x * ∑ i, v i t x * Dζ (Pi.single i 1) x)
  eq_μ : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ (ζ : E d → ℝ) (Dζ : (Fin d → ℕ) → E d → ℝ),
    IsSobolevWitness 1 2 Ω ζ Dζ →
      ∫ x in Ω, μ t x * ζ x = ∫ x in Ω, (M.A * deriv M.Ψ (φ t x) * ζ x +
        M.B * (∑ i, Dφ (Pi.single i 1) t x * Dζ (Pi.single i 1) x) - χ * σ t x * ζ x)
  eq_σ : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
    ∀ (ζ : E d → ℝ) (Dζ : (Fin d → ℕ) → E d → ℝ) (g : E d → ℝ),
    IsSobolevWitness 1 ℓ Ω ζ Dζ → IsTraceOn ℓ Ω ζ Dζ g →
      σt t ζ = (∫ x in Ω, (-(M.n (φ t x) * ∑ i, (M.D * Dσ (Pi.single i 1) t x -
            χ * Dφ (Pi.single i 1) t x) * Dζ (Pi.single i 1) x) -
          M.S (φ t x) (μ t x) (σ t x) * ζ x +
          σ t x * ∑ i, v i t x * Dζ (Pi.single i 1) x)) +
        ∫ x, b * (M.σInfty t x - trσ t x) * g x ∂(surfaceMeasure Ω)
  eq_p : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ (ζ : E d → ℝ) (Dζ : (Fin d → ℕ) → E d → ℝ),
    IsSobolevWitness 1 2 Ω ζ Dζ →
      ∫ x in Ω, ∑ i, Dp (Pi.single i 1) t x * Dζ (Pi.single i 1) x =
        ∫ x in Ω, (1 / K * M.Γv t x * ζ x +
          (μ t x + χ * σ t x) * ∑ i, Dφ (Pi.single i 1) t x * Dζ (Pi.single i 1) x)
  eq_v : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ w : Fin d → E d → ℝ,
    (∀ i, MemLp (w i) 2 (volume.restrict Ω)) →
      ∫ x in Ω, ∑ i, v i t x * w i x =
        ∫ x in Ω, ∑ i, -(K * (Dp (Pi.single i 1) t x -
          (μ t x + χ * σ t x) * Dφ (Pi.single i 1) t x)) * w i x

/-- **Weak solution with the pressure and velocity regularity (2.13).** A `WeakSolution` whose
pressure also lies in `L^q(0, T; H²)` (the witnesses `Dp` up to order two) and whose velocity
components lie in `L^q(0, T; H¹)` (witnesses `Dv i`). Theorem 2.1 uses `q = 8/7`.

Source: H. Garcke and K. F. Lam, arXiv:1608.08758v2, Theorem 2.1, (2.13). -/
structure RegularWeakSolution (M : Model d) (K χ b : ℝ) (Ω : Set (E d)) (T : ℝ)
    (sφ ℓ sσ kp q : ℝ≥0∞) (φ μ σ p : ℝ → E d → ℝ) (v : Fin d → ℝ → E d → ℝ) extends
    WeakSolution M K χ b Ω T sφ ℓ sσ kp φ μ σ p v where
  -- Weak spatial derivatives `D^α vᵢ(t)` of the velocity components.
  Dv : Fin d → (Fin d → ℕ) → ℝ → E d → ℝ
  p_h2 : IsBochnerSobolev 2 2 q Ω T p Dp
  v_h1 : ∀ i, IsBochnerSobolev 1 2 q Ω T (v i) (Dv i)

/-- **Left-hand side of the energy estimate (2.14).** For a `RegularWeakSolution`, the sum of
the following quantities, with values in `ℝ≥0∞`:

* `‖φ‖_{L^∞(H¹)} + ‖φ‖_{L²(H³)} + ‖φ‖_{L^{sφ}((H¹)*)} + ‖∂ₜφ‖_{L^{sφ}((H¹)*)}`;
* `‖σ‖_{L^∞(L²)} + ‖σ‖_{L^{sσ}((W^{1,ℓ})*)} + ‖∂ₜσ‖_{L^{sσ}((W^{1,ℓ})*)} + ‖σ‖_{L²(H¹)}`;
* `‖μ‖_{L²(H¹)} + b^{1/2} ‖trσ‖_{L²(L²(∂Ω))} + ‖p‖_{L^{kp}(H¹)} + ‖p‖_{L^q(H²)}`;
* `K^{-1/2}` times the sum of `∑ᵢ ‖vᵢ‖_{L²(L²)}`, `∑ᵢ ‖vᵢ‖_{L^q(H¹)}`,
  `‖div (φ v)‖_{L^{sφ}((H¹)*)}` and `‖div (σ v)‖_{L^{sσ}((W^{1,ℓ})*)}`.

Intersection norms are sums, `W^{1,s}(0, T; X)` norms are `‖u‖_{L^s(X)} + ‖∂ₜu‖_{L^s(X)}`,
dual norms are `dualNorm`, and `div (φ v)`, `div (σ v)` are the functionals
`ζ ↦ -∫_Ω φ v · ∇ζ`, `ζ ↦ -∫_Ω σ v · ∇ζ` of the weak forms (2.12a) and (2.12c). The factors
`b^{1/2}` and `K^{-1/2}` are `ENNReal.ofReal (√b)` and `ENNReal.ofReal (1 / √K)`; the latter
is `0` at `K = 0`.

Source: H. Garcke and K. F. Lam, arXiv:1608.08758v2, Theorem 2.1, (2.14). -/
noncomputable def RegularWeakSolution.normSum {M : Model d} {K χ b : ℝ} {Ω : Set (E d)} {T : ℝ}
    {sφ ℓ sσ kp q : ℝ≥0∞} {φ μ σ p : ℝ → E d → ℝ} {v : Fin d → ℝ → E d → ℝ}
    (S : RegularWeakSolution M K χ b Ω T sφ ℓ sσ kp q φ μ σ p v) : ℝ≥0∞ :=
  bochnerSobolevNorm 1 2 ⊤ Ω T S.Dφ + bochnerSobolevNorm 3 2 2 Ω T S.Dφ +
    eLpNorm (fun t => dualNorm 2 Ω fun ζ _ => ∫ x in Ω, φ t x * ζ x) sφ
      (volume.restrict (Ioo 0 T)) +
    eLpNorm (fun t => dualNorm 2 Ω fun ζ _ => S.φt t ζ) sφ (volume.restrict (Ioo 0 T)) +
    bochnerSobolevNorm 0 2 ⊤ Ω T S.Dσ +
    eLpNorm (fun t => dualNorm ℓ Ω fun ζ _ => ∫ x in Ω, σ t x * ζ x) sσ
      (volume.restrict (Ioo 0 T)) +
    eLpNorm (fun t => dualNorm ℓ Ω fun ζ _ => S.σt t ζ) sσ (volume.restrict (Ioo 0 T)) +
    bochnerSobolevNorm 1 2 2 Ω T S.Dσ + bochnerSobolevNorm 1 2 2 Ω T S.Dμ +
    ENNReal.ofReal (Real.sqrt b) *
      eLpNorm (fun t => eLpNorm (S.trσ t) 2 (surfaceMeasure Ω)) 2 (volume.restrict (Ioo 0 T)) +
    bochnerSobolevNorm 1 2 kp Ω T S.Dp + bochnerSobolevNorm 2 2 q Ω T S.Dp +
    ENNReal.ofReal (1 / Real.sqrt K) *
      (∑ i, eLpNorm (fun t => eLpNorm (v i t) 2 (volume.restrict Ω)) 2
          (volume.restrict (Ioo 0 T)) +
        ∑ i, bochnerSobolevNorm 1 2 q Ω T (S.Dv i) +
        eLpNorm (fun t => dualNorm 2 Ω fun _ Dζ =>
          -∫ x in Ω, φ t x * ∑ i, v i t x * Dζ (Pi.single i 1) x) sφ
            (volume.restrict (Ioo 0 T)) +
        eLpNorm (fun t => dualNorm ℓ Ω fun _ Dζ =>
          -∫ x in Ω, σ t x * ∑ i, v i t x * Dζ (Pi.single i 1) x) sσ
            (volume.restrict (Ioo 0 T)))

/-! ### Test functions on the space-time cylinder -/

/-- **Test function on `(0, T) × Ω`.** A function `ψ(t, x)` that is `C^∞` on `ℝ × ℝᵈ` with
compact support contained in `(0, T) × Ω`. Smoothness is `ContDiff ℝ ∞`, not the analytic
`ContDiff ℝ ⊤`.

Source: L. C. Evans, *Partial Differential Equations*, 2nd ed. (2010), Appendix A.3 (the space
`C_c^∞(U)` for the open set `U = (0, T) × Ω`). -/
def IsSpaceTimeTestFunction (Ω : Set (E d)) (T : ℝ) (ψ : ℝ → E d → ℝ) : Prop :=
  ContDiff ℝ ∞ (Function.uncurry ψ) ∧ HasCompactSupport (Function.uncurry ψ) ∧
    tsupport (Function.uncurry ψ) ⊆ Ioo 0 T ×ˢ Ω

/-- **Convergence against test functions on `(0, T) × Ω`.** A sequence `uⱼ(t, x)` converges to
`w(t, x)` when `∫_Q uⱼ ψ → ∫_Q w ψ` for every test function `ψ` on `Q = (0, T) × Ω`
(`IsSpaceTimeTestFunction`), the integrals taken for the product Lebesgue measure.

Source: H. Garcke and K. F. Lam, arXiv:1608.08758v2, Section 6 (the weak formulation is tested
against `δ ∈ C_c^∞(0, T)` to pass to the limits of Theorems 2.3 and 2.4). -/
def TendstoAgainstTest (Ω : Set (E d)) (T : ℝ) (u : ℕ → ℝ → E d → ℝ) (w : ℝ → E d → ℝ) :
    Prop :=
  ∀ ψ : ℝ → E d → ℝ, IsSpaceTimeTestFunction Ω T ψ →
    Tendsto (fun j => ∫ z in Ioo 0 T ×ˢ Ω, u j z.1 z.2 * ψ z.1 z.2) atTop
      (𝓝 (∫ z in Ioo 0 T ×ˢ Ω, w z.1 z.2 * ψ z.1 z.2))

/-! ### Elementary properties -/

private theorem mem_multiIndices {k : ℕ} {α : Fin d → ℕ} : α ∈ multiIndices d k ↔ ∑ i, α i ≤ k := by
  simp only [multiIndices, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro h i
  have := Finset.single_le_sum (fun j _ => Nat.zero_le (α j)) (Finset.mem_univ i)
  omega

/-- **The coefficient assumptions are monotone in the chemotaxis coefficient.** If the
coefficients `M` satisfy Assumption 2.1 (A1), (A2), (A3), (A5) for a chemotaxis coefficient `χ₁`
(`CoefficientAssumptions M χ₁`), and `0 < χ ≤ χ₁`, then they satisfy it for `χ`: only (A1)
`χ > 0` and the condition `A > 2 χ² / (D R₁)` of (2.8) involve `χ`, and the latter weakens as
`χ` decreases.

Source: H. Garcke and K. F. Lam, arXiv:1608.08758v2, Assumption 2.1 (A1), (A5), (2.8). -/
theorem CoefficientAssumptions.mono {M : Model d} {χ₁ χ : ℝ}
    (h : CoefficientAssumptions M χ₁) (hχ : 0 < χ) (hχχ₁ : χ ≤ χ₁) :
    CoefficientAssumptions M χ := by
  obtain ⟨hA, hB, hD, -, hm, hn, hmn, h1, h2, h3, h4, hΨ, hΨ0, R₀, R₁, R₂, hR₀, hR₁, hR₂,
    hΘ, hlow, hAχ, hcase⟩ := h
  refine ⟨hA, hB, hD, hχ, hm, hn, hmn, h1, h2, h3, h4, hΨ, hΨ0, R₀, R₁, R₂, hR₀, hR₁, hR₂,
    hΘ, hlow, lt_of_le_of_lt ?_ hAχ, hcase⟩
  have hDR : 0 < M.D * R₁ := mul_pos hD hR₁
  have hsq : χ ^ 2 ≤ χ₁ ^ 2 := pow_le_pow_left₀ hχ.le hχχ₁ 2
  gcongr

/-- **Weak derivatives are locally integrable.** If `g` is the weak derivative `D^α u` of `u` on
`Ω` (`IsWeakDerivOn Ω α u g`), then `u` and `g` are locally integrable on `Ω`.

Source: L. C. Evans, *Partial Differential Equations*, 2nd ed. (2010), §5.2.1, Definition. -/
theorem IsWeakDerivOn.locallyIntegrableOn {Ω : Set (E d)} {α : Fin d → ℕ} {u g : E d → ℝ}
    (h : IsWeakDerivOn Ω α u g) : LocallyIntegrableOn u Ω ∧ LocallyIntegrableOn g Ω :=
  ⟨h.1, h.2.1⟩

end Domains.Biology.CancerGenomics.CahnHilliardDarcyChemotaxis
