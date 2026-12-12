/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.CylinderSobolev
public import MathlibExt.Analysis.PDE.NeumannCylinder
public import MathlibExt.Analysis.PDE.PoissonDirichlet

/-!
# The Cahn–Hilliard–nutrient tumour model with Dirichlet boundary data

H. Garcke and K. F. Lam study the phase-field tumour model

`∂_t φ = Δμ + (λ_p σ - λ_a) h(φ)`,
`μ = (γ/ε) Ψ'(φ) - γ ε Δφ - χ σ`,
`κ ∂_t σ = div(D(φ)(∇σ - η ∇φ)) - λ_c σ h(φ)`,

on a bounded `C²` domain of `ℝ³`, with the non-homogeneous Dirichlet data `φ = -1`,
`μ = μ_∞`, `σ = σ_∞` on the boundary. The Dirichlet condition on `φ` gives a Poincaré
inequality for `φ + 1`, so no mass constraint is needed, and the condition on `μ` controls the
chemical potential without estimating its mean — the analytic difference from the Neumann
problem.

The weak derivatives, the cylinder test functions and the Sobolev classes are the
repository's (`MathlibExt.Analysis.PDE.CylinderSobolev`); the Dirichlet conditions are
membership in `H¹₀` (`MathlibExt.Analysis.PDE.PoissonDirichlet.MemH10On`) of the shifted
unknowns, and the domain is `MathlibExt.Analysis.PDE.NeumannCylinder.IsSmoothBoundedDomain`.
The neighbouring Cahn–Hilliard–Darcy modules in `Domains/Biology/CancerGenomics` model a
different system (with a velocity field and Neumann data) and share no definition with this
one.

## Main definitions

* `Model`: the parameters `ε, γ, χ, η, κ`, the rates `λ_p, λ_a, λ_c`, the mobility `D`, the
  interpolation `h`, and the potential `Ψ` with its derivative.
* `Assumptions`: the source's Assumption 1 — `D` and `h` continuous and bounded with
  `0 < D₀ ≤ D ≤ D₁` and `0 ≤ h ≤ h_∞`, `Ψ ≥ 0` of class `C¹` with the growth condition
  `|Ψ'(y)|^s ≤ k₁(1 + Ψ(y))` for some `s ∈ (1, 2]`, and the positivity of the constants.
* `IsWeakSolution`: a weak solution with the Dirichlet data, in the repository's cylinder
  Sobolev vocabulary.
* `Model.withKappa`: the same model with another nutrient relaxation, for the `κ`-uniform
  energy bound.
* `energy`: the Ginzburg–Landau–nutrient energy
  `∫ ((γ/ε) Ψ(φ) + (γ ε/2)|∇φ|² + (κ/2) σ²)`.

## Main results

* `energy_nonneg`: the energy is nonnegative under the assumptions.
* `interpolation_mem_Icc`: the growth interpolation stays in `[0, h_∞]`.

The existence theorem with its energy bound and the continuous dependence are stated in
`WantedExt.Biology.CancerGenomics.CahnHilliardNutrientDirichletWanted`.

## References

* H. Garcke and K. F. Lam, "Analysis of a Cahn–Hilliard system with non-zero Dirichlet
  conditions modeling tumor growth with chemotaxis", arXiv:1604.00287,
  <https://doi.org/10.48550/arXiv.1604.00287>, Section 2: Assumption 1, Definition 2.1,
  Theorem 2.2 (existence and the energy inequality), Assumption 2 and Theorem 2.4 (continuous
  dependence).
-/

open MeasureTheory Set

open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.CylinderSobolev
open MathlibExt.Analysis.PDE.NeumannCylinder (IsSmoothBoundedDomain)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (MemH10On)

@[expose] public section

namespace Domains.Biology.CancerGenomics.CahnHilliardNutrientDirichlet

/-- **Parameters of the Cahn–Hilliard–nutrient tumour model**: the interface width `ε`, the
surface tension `γ`, the chemotaxis `χ`, the active transport `η`, the nutrient relaxation
`κ`, the proliferation, apoptosis and consumption rates, the mobility `D`, the growth
interpolation `h`, and the potential `Ψ` with its derivative `Ψ'`.

Source: H. Garcke and K. F. Lam, arXiv:1604.00287, Section 2, the system and its
parameters. -/
structure Model where
  /-- Interface width. -/
  ε : ℝ
  /-- Surface-tension constant. -/
  γ : ℝ
  /-- Chemotaxis coefficient. -/
  χ : ℝ
  /-- Active-transport coefficient. -/
  η : ℝ
  /-- Nutrient relaxation constant. -/
  κ : ℝ
  /-- Proliferation rate. -/
  lamP : ℝ
  /-- Apoptosis rate. -/
  lamA : ℝ
  /-- Consumption rate. -/
  lamC : ℝ
  /-- Nutrient mobility. -/
  D : ℝ → ℝ
  /-- Growth interpolation, `h(-1) = 0` and `h(1) = 1`. -/
  h : ℝ → ℝ
  /-- Double-well potential. -/
  Ψ : ℝ → ℝ
  /-- Derivative of the potential. -/
  Ψ' : ℝ → ℝ

/-- **Assumption 1 of the source**: positive constants, a continuous mobility between `D₀` and
`D₁`, a continuous interpolation between `0` and `h_∞` with `h(-1) = 0` and `h(1) = 1`, and a
nonnegative `C¹` potential with the growth condition `|Ψ'(y)|^s ≤ k₁(1 + Ψ(y))` for some
`s ∈ (1, 2]`.

Source: H. Garcke and K. F. Lam, arXiv:1604.00287, Section 2, Assumption 1. -/
structure Assumptions (M : Model) : Prop where
  /-- The interface width, surface tension and nutrient relaxation are positive. -/
  pos : 0 < M.ε ∧ 0 < M.γ ∧ 0 < M.κ
  /-- The chemotaxis and active-transport coefficients are nonnegative. -/
  transport_nonneg : 0 ≤ M.χ ∧ 0 ≤ M.η
  /-- The rates are nonnegative. -/
  rates_nonneg : 0 ≤ M.lamP ∧ 0 ≤ M.lamA ∧ 0 ≤ M.lamC
  /-- The mobility is continuous and bounded between two positive constants. -/
  mobility : Continuous M.D ∧ ∃ D₀ D₁ : ℝ, 0 < D₀ ∧ ∀ y, D₀ ≤ M.D y ∧ M.D y ≤ D₁
  /-- The interpolation is continuous, between `0` and `h_∞`, and interpolates the phases. -/
  interpolation : Continuous M.h ∧ (∃ hinf : ℝ, ∀ y, 0 ≤ M.h y ∧ M.h y ≤ hinf) ∧
    M.h (-1) = 0 ∧ M.h 1 = 1
  /-- The potential is nonnegative and `C¹` with the stated derivative. -/
  potential : (∀ y, 0 ≤ M.Ψ y) ∧ (∀ y, HasDerivAt M.Ψ (M.Ψ' y) y) ∧ Continuous M.Ψ'
  /-- The growth condition on the derivative of the potential. -/
  growth : ∃ s k₁ : ℝ, 1 < s ∧ s ≤ 2 ∧ 0 < k₁ ∧ ∀ y, |M.Ψ' y| ^ s ≤ k₁ * (1 + M.Ψ y)

namespace Assumptions

variable {M : Model} (hM : Assumptions M)
include hM

/-- **The interpolation stays between `0` and its bound.** -/
theorem interpolation_mem_Icc : ∃ hinf : ℝ, ∀ y, M.h y ∈ Icc (0 : ℝ) hinf := by
  obtain ⟨-, ⟨hinf, hbound⟩, -, -⟩ := hM.interpolation
  exact ⟨hinf, fun y => ⟨(hbound y).1, (hbound y).2⟩⟩

end Assumptions

/-- **The Ginzburg–Landau–nutrient energy**
`E(φ, σ) = ∫_Ω ((γ/ε) Ψ(φ) + (γ ε/2) |∇φ|² + (κ/2) σ²)`, with `g` the weak gradient of `φ`.

Source: H. Garcke and K. F. Lam, arXiv:1604.00287, Section 2, the energy of the system. -/
noncomputable def energy (M : Model) (Ω : Set (E 3)) (φ σ : E 3 → ℝ) (g : Fin 3 → E 3 → ℝ) :
    ℝ :=
  ∫ x in Ω, (M.γ / M.ε * M.Ψ (φ x) + M.γ * M.ε / 2 * ∑ i, (g i x) ^ 2 +
    M.κ / 2 * (σ x) ^ 2)

/-- **The energy is nonnegative.** Each of its three terms is, under the assumptions.

Source: H. Garcke and K. F. Lam, arXiv:1604.00287, Section 2 (the energy of the system). -/
theorem energy_nonneg {M : Model} (hM : Assumptions M) (Ω : Set (E 3)) (φ σ : E 3 → ℝ)
    (g : Fin 3 → E 3 → ℝ) : 0 ≤ energy M Ω φ σ g := by
  obtain ⟨hε, hγ, hκ⟩ := hM.pos
  refine integral_nonneg fun x => ?_
  simp only [Pi.zero_apply]
  have h1 : 0 ≤ M.γ / M.ε * M.Ψ (φ x) :=
    mul_nonneg (by positivity) (hM.potential.1 (φ x))
  have h2 : 0 ≤ M.γ * M.ε / 2 * ∑ i, (g i x) ^ 2 := by positivity
  have h3 : 0 ≤ M.κ / 2 * (σ x) ^ 2 := by positivity
  linarith

/-- **A weak solution with Dirichlet data.** On the cylinder `Ω × (0, T)`, the phase field,
the chemical potential and the nutrient satisfy the three equations weakly, take the Dirichlet
data `φ = -1`, `μ = μ_∞`, `σ = σ_∞` on the boundary — as membership of the shifted unknowns in
`H¹₀(Ω)` at almost every time — and the initial data at `t = 0`.

Source: H. Garcke and K. F. Lam, arXiv:1604.00287, Section 2, Definition 2.1. -/
def IsWeakSolution (M : Model) (Ω : Set (E 3)) (T : ℝ) (muInf sigInf : ℝ → E 3 → ℝ)
    (φ₀ σ₀ : E 3 → ℝ) (φ mu sig : ℝ → E 3 → ℝ) : Prop :=
  -- the Dirichlet conditions, as vanishing traces of the shifted unknowns
  (∀ t ∈ Ioo (0 : ℝ) T, MemH10On Ω (fun x => φ t x + 1)) ∧
    (∀ t ∈ Ioo (0 : ℝ) T, MemH10On Ω (fun x => mu t x - muInf t x)) ∧
    (∀ t ∈ Ioo (0 : ℝ) T, MemH10On Ω (fun x => sig t x - sigInf t x)) ∧
    -- the phase-field equation `∂_t φ = Δμ + (λ_p σ - λ_a) h(φ)`
    (∃ dtφ Lmu : ℝ → E 3 → ℝ, IsWeakTimeDerivOn T Ω φ dtφ ∧
      (∀ t ∈ Ioo (0 : ℝ) T, IsWeakLaplacianOn Ω (mu t) (Lmu t)) ∧
      ∀ t ∈ Ioo (0 : ℝ) T, ∀ᵐ x ∂volume.restrict Ω,
        dtφ t x = Lmu t x + (M.lamP * sig t x - M.lamA) * M.h (φ t x)) ∧
    -- the chemical potential `μ = (γ/ε) Ψ'(φ) - γ ε Δφ - χ σ`
    (∃ Lφ : ℝ → E 3 → ℝ, (∀ t ∈ Ioo (0 : ℝ) T, IsWeakLaplacianOn Ω (φ t) (Lφ t)) ∧
      ∀ t ∈ Ioo (0 : ℝ) T, ∀ᵐ x ∂volume.restrict Ω,
        mu t x = M.γ / M.ε * M.Ψ' (φ t x) - M.γ * M.ε * Lφ t x - M.χ * sig t x) ∧
    -- the nutrient equation `κ ∂_t σ = div(D(φ)(∇σ - η ∇φ)) - λ_c σ h(φ)`
    (∃ dtσ divFlux : ℝ → E 3 → ℝ, ∃ gφ gσ : Fin 3 → ℝ → E 3 → ℝ,
      IsWeakTimeDerivOn T Ω sig dtσ ∧
      (∀ i, ∀ t ∈ Ioo (0 : ℝ) T, IsWeakDerivOn Ω (Pi.single i 1) (φ t) (gφ i t)) ∧
      (∀ i, ∀ t ∈ Ioo (0 : ℝ) T, IsWeakDerivOn Ω (Pi.single i 1) (sig t) (gσ i t)) ∧
      (∀ t ∈ Ioo (0 : ℝ) T,
        IsWeakDivergenceOn Ω (fun i x => M.D (φ t x) * (gσ i t x - M.η * gφ i t x))
          (divFlux t)) ∧
      ∀ t ∈ Ioo (0 : ℝ) T, ∀ᵐ x ∂volume.restrict Ω,
        M.κ * dtσ t x = divFlux t x - M.lamC * sig t x * M.h (φ t x)) ∧
    -- the initial data
    (∀ᵐ x ∂volume.restrict Ω, φ 0 x = φ₀ x) ∧
    ∀ᵐ x ∂volume.restrict Ω, sig 0 x = σ₀ x

/-- **The same model with another nutrient relaxation.** The source's energy bound has a
constant independent of `κ`, which is stated by varying this field alone.

Source: H. Garcke and K. F. Lam, arXiv:1604.00287, Section 2, Theorem 2.2 (the constant is
independent of `κ`). -/
def Model.withKappa (M : Model) (κ : ℝ) : Model := { M with κ := κ }

/-- **Admissible data** for the problem: the shifted initial phase field is in `H¹₀`, the
potential of the initial phase field is integrable, the initial nutrient is square integrable,
and the boundary data are square integrable in time with values in `H¹` and have square
integrable time derivatives.

Source: H. Garcke and K. F. Lam, arXiv:1604.00287, Section 2, Assumption 1 (the data). -/
def IsAdmissibleData (M : Model) (Ω : Set (E 3)) (T : ℝ) (muInf sigInf : ℝ → E 3 → ℝ)
    (φ₀ σ₀ : E 3 → ℝ) : Prop :=
  MemH10On Ω (fun x => φ₀ x + 1) ∧ IntegrableOn (fun x => M.Ψ (φ₀ x)) Ω ∧
    MemLp σ₀ 2 (volume.restrict Ω) ∧
    MemLqSobolev 2 1 2 T Ω muInf ∧ MemLqSobolev 2 1 2 T Ω sigInf ∧
    MemH1TimeSobolev 0 T Ω muInf ∧ MemH1TimeSobolev 0 T Ω sigInf

end Domains.Biology.CancerGenomics.CahnHilliardNutrientDirichlet
