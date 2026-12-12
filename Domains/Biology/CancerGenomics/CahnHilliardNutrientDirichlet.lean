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
public import Domains.Biology.CancerGenomics.CahnHilliardDarcyChemotaxis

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

The weak derivatives and the cylinder Sobolev classes are the repository's
(`MathlibExt.Analysis.PDE.CylinderSobolev`); the Bochner–Sobolev classes, the Sobolev
witnesses and the dual time derivative with initial value come from
`Domains.Biology.CancerGenomics.CahnHilliardDarcyChemotaxis`, which introduced them for the
same authors' Cahn–Hilliard–Darcy paper; the Dirichlet conditions are membership in `H¹₀`
(`MathlibExt.Analysis.PDE.PoissonDirichlet.MemH10On`) of the shifted unknowns, and the domain
is `MathlibExt.Analysis.PDE.NeumannCylinder.IsSmoothBoundedDomain`.

## Main definitions

* `Model`: the parameters `ε, γ, χ, η, κ`, the rates `λ_p, λ_a, λ_c`, the mobility `D`, the
  interpolation `h`, and the potential `Ψ` with its derivative.
* `Assumptions`: the source's Assumption 1 — `D` and `h` continuous and bounded with
  `0 < D₀ ≤ D ≤ D₁` and `0 ≤ h ≤ h_∞`, `Ψ ≥ 0` of class `C¹` with the growth condition
  `|Ψ'(y)|^s ≤ k₁(1 + Ψ(y))` for some `s ∈ (1, 2]`, and the positivity of the constants.
* `WeakSolution`: Definition 2.1 — the three equations in integrated weak form against
  `H¹₀(Ω)` test functions, the Bochner–Sobolev classes of the unknowns, and the time
  derivatives in `L²(0, T; H⁻¹(Ω))` carrying the initial values.
* `estimateLhs`, `estimateRhs`: the two sides of the energy estimate (2.3).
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
  conditions modeling tumor growth with chemotaxis",
  *Discrete Contin. Dyn. Syst.* 37(8) (2017), 4277–4308,
  <https://doi.org/10.3934/dcds.2017183>; preprint arXiv:1604.00287,
  <https://doi.org/10.48550/arXiv.1604.00287>. Section 2: Assumption 1, Definition 2.1,
  Theorem 2.2 (existence and the energy inequality), Assumption 2 and Theorem 2.4 (continuous
  dependence); numbering of arXiv:1604.00287v2, the accepted version.
-/

open MeasureTheory Set
open scoped ENNReal NNReal Topology

open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.CylinderSobolev
open MathlibExt.Analysis.PDE.NeumannCylinder (IsSmoothBoundedDomain)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (MemH10On)
open Domains.Biology.CancerGenomics.CahnHilliardDarcyChemotaxis (IsSobolevWitness
  witnessSobolevNorm IsBochnerSobolev bochnerSobolevNorm IsWeakTimeDerivDual)

@[expose] public section

namespace Domains.Biology.CancerGenomics.CahnHilliardNutrientDirichlet

/-- **Parameters of the Cahn–Hilliard–nutrient tumour model**: the interface width `ε`, the
surface tension `γ`, the chemotaxis `χ`, the active transport `η`, the nutrient relaxation
`κ`, the proliferation, apoptosis and consumption rates, the mobility `D`, the growth
interpolation `h`, and the potential `Ψ` with its derivative `Ψ'`.

Source: H. Garcke and K. F. Lam, *Discrete Contin. Dyn. Syst.* 37(8) (2017), 4277–4308,
Section 1, the system and its parameters (numbering of arXiv:1604.00287v2). -/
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
  /-- Potential. -/
  Ψ : ℝ → ℝ
  /-- Derivative of the potential. -/
  Ψ' : ℝ → ℝ

/-- **Assumption 1 of the source**: positive constants, a continuous mobility between `D₀` and
`D₁`, a continuous interpolation between `0` and `h_∞` with `h(-1) = 0` and `h(1) = 1`, and a
nonnegative `C¹` potential with the growth condition `|Ψ'(y)|^s ≤ k₁(1 + Ψ(y))` for some
`s ∈ (1, 2]`, written as a convex function plus a perturbation with bounded second
derivative.

Source: H. Garcke and K. F. Lam, *Discrete Contin. Dyn. Syst.* 37(8) (2017), 4277–4308,
Section 2, Assumption 1 (numbering of arXiv:1604.00287v2). -/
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
  /-- The potential is a convex function plus a perturbation with bounded second derivative. -/
  decomposition : ∃ Ψ₁ Ψ₂ Ψ₂' Ψ₂'' : ℝ → ℝ, (∀ y, M.Ψ y = Ψ₁ y + Ψ₂ y) ∧
    ConvexOn ℝ Set.univ Ψ₁ ∧ (∀ y, HasDerivAt Ψ₂ (Ψ₂' y) y) ∧
    (∀ y, HasDerivAt Ψ₂' (Ψ₂'' y) y) ∧ ∃ c : ℝ, ∀ y, |Ψ₂'' y| ≤ c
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

Source: H. Garcke and K. F. Lam, *Discrete Contin. Dyn. Syst.* 37(8) (2017), 4277–4308,
Section 3, the energy identity behind the a priori estimates (numbering of
arXiv:1604.00287v2); the functional is written out here. -/
noncomputable def energy (M : Model) (Ω : Set (E 3)) (φ σ : E 3 → ℝ) (g : Fin 3 → E 3 → ℝ) :
    ℝ :=
  ∫ x in Ω, (M.γ / M.ε * M.Ψ (φ x) + M.γ * M.ε / 2 * ∑ i, (g i x) ^ 2 +
    M.κ / 2 * (σ x) ^ 2)

/-- **The energy is nonnegative.** Each of its three terms is, under the assumptions.

Source: H. Garcke and K. F. Lam, *Discrete Contin. Dyn. Syst.* 37(8) (2017), 4277–4308,
Section 3 (the energy identity); the nonnegativity is derived here. -/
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

/-- **The same model with another nutrient relaxation.** The source's energy estimate has a
constant independent of `κ`, which is stated by varying this field alone.

Source: H. Garcke and K. F. Lam, *Discrete Contin. Dyn. Syst.* 37(8) (2017), 4277–4308,
Section 2, Theorem 2.2 (the constant is independent of `κ`). -/
def Model.withKappa (M : Model) (κ : ℝ) : Model := { M with κ := κ }

/-- **A weak solution with Dirichlet data** (Definition 2.1). On the cylinder `Ω × (0, T)`:
`φ + 1` lies in `L^∞(0, T; H¹₀(Ω))` and `φ` has a time derivative in `L²(0, T; H⁻¹(Ω))` with
initial value `φ₀`; `μ - μ_∞` lies in `L²(0, T; H¹₀(Ω))`; `σ - σ_∞` lies in
`L²(0, T; H¹₀(Ω))`, `σ` in `L^∞(0, T; L²(Ω))`, and `σ` has a time derivative in
`L²(0, T; H⁻¹(Ω))` with initial value `σ₀`; and the three equations (2.2a)–(2.2c) hold
against every `H¹₀(Ω)` test function at almost every time. The initial values are carried by
the weak time derivatives (`IsWeakTimeDerivDual`), which is how Definition 2.1 attains them.

The weak derivatives, the Bochner–Sobolev classes and the dual time derivative are the ones
the neighbouring Cahn–Hilliard–Darcy modules introduced for the same authors' Darcy paper
(`Domains.Biology.CancerGenomics.CahnHilliardDarcyChemotaxis`).

Source: H. Garcke and K. F. Lam, *Discrete Contin. Dyn. Syst.* 37(8) (2017), 4277–4308,
Section 2, Definition 2.1 with (2.2a)–(2.2c) (numbering of arXiv:1604.00287v2). -/
structure WeakSolution (M : Model) (Ω : Set (E 3)) (T : ℝ) (muInf sigInf : ℝ → E 3 → ℝ)
    (φ₀ σ₀ : E 3 → ℝ) (φ mu sig : ℝ → E 3 → ℝ) where
  /-- Weak spatial derivatives of the phase field. -/
  Dφ : (Fin 3 → ℕ) → ℝ → E 3 → ℝ
  /-- Weak spatial derivatives of the chemical potential. -/
  Dmu : (Fin 3 → ℕ) → ℝ → E 3 → ℝ
  /-- Weak spatial derivatives of the nutrient. -/
  Dsig : (Fin 3 → ℕ) → ℝ → E 3 → ℝ
  /-- The pairing `⟨∂_t φ(t), ζ⟩`. -/
  φt : ℝ → (E 3 → ℝ) → ℝ
  /-- The pairing `⟨∂_t σ(t), ζ⟩`. -/
  sigt : ℝ → (E 3 → ℝ) → ℝ
  /-- `φ ∈ L^∞(0, T; H¹(Ω))`. -/
  φ_linfty_h1 : IsBochnerSobolev 1 2 ⊤ Ω T φ Dφ
  /-- `φ + 1` vanishes on the boundary at almost every time. -/
  φ_dirichlet : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), MemH10On Ω fun x => φ t x + 1
  /-- `∂_t φ ∈ L²(0, T; H⁻¹(Ω))` with initial value `φ₀`. -/
  φ_time : IsWeakTimeDerivDual 2 2 Ω T φ φ₀ φt
  /-- `μ ∈ L²(0, T; H¹(Ω))`. -/
  mu_l2_h1 : IsBochnerSobolev 1 2 2 Ω T mu Dmu
  /-- `μ - μ_∞` vanishes on the boundary at almost every time. -/
  mu_dirichlet : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), MemH10On Ω fun x => mu t x - muInf t x
  /-- `σ ∈ L²(0, T; H¹(Ω))`. -/
  sig_l2_h1 : IsBochnerSobolev 1 2 2 Ω T sig Dsig
  /-- `σ ∈ L^∞(0, T; L²(Ω))`. -/
  sig_linfty_l2 : IsBochnerSobolev 0 2 ⊤ Ω T sig Dsig
  /-- `σ - σ_∞` vanishes on the boundary at almost every time. -/
  sig_dirichlet : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), MemH10On Ω fun x => sig t x - sigInf t x
  /-- `∂_t σ ∈ L²(0, T; H⁻¹(Ω))` with initial value `σ₀`. -/
  sig_time : IsWeakTimeDerivDual 2 2 Ω T sig σ₀ sigt
  /-- Equation (2.2a): `⟨∂_t φ, ζ⟩ = -∫ ∇μ · ∇ζ + ∫ (λ_p σ - λ_a) h(φ) ζ`. -/
  eq_φ : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ (ζ : E 3 → ℝ) (Dζ : (Fin 3 → ℕ) → E 3 → ℝ),
    IsSobolevWitness 1 2 Ω ζ Dζ → MemH10On Ω ζ →
      φt t ζ = ∫ x in Ω, (-(∑ i, Dmu (Pi.single i 1) t x * Dζ (Pi.single i 1) x) +
        (M.lamP * sig t x - M.lamA) * M.h (φ t x) * ζ x)
  /-- Equation (2.2b): `∫ μ ζ = ∫ ((γ/ε) Ψ'(φ) ζ + γ ε ∇φ · ∇ζ - χ σ ζ)`. -/
  eq_mu : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ (ζ : E 3 → ℝ) (Dζ : (Fin 3 → ℕ) → E 3 → ℝ),
    IsSobolevWitness 1 2 Ω ζ Dζ → MemH10On Ω ζ →
      ∫ x in Ω, mu t x * ζ x = ∫ x in Ω, (M.γ / M.ε * M.Ψ' (φ t x) * ζ x +
        M.γ * M.ε * (∑ i, Dφ (Pi.single i 1) t x * Dζ (Pi.single i 1) x) -
        M.χ * sig t x * ζ x)
  /-- Equation (2.2c): `κ ⟨∂_t σ, ζ⟩ = -∫ D(φ)(∇σ - η ∇φ) · ∇ζ - λ_c ∫ σ h(φ) ζ`. -/
  eq_sig : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ (ζ : E 3 → ℝ) (Dζ : (Fin 3 → ℕ) → E 3 → ℝ),
    IsSobolevWitness 1 2 Ω ζ Dζ → MemH10On Ω ζ →
      M.κ * sigt t ζ = ∫ x in Ω, (-(M.D (φ t x) * ∑ i, (Dsig (Pi.single i 1) t x -
          M.η * Dφ (Pi.single i 1) t x) * Dζ (Pi.single i 1) x) -
        M.lamC * sig t x * M.h (φ t x) * ζ x)

/-- **The left-hand side of the energy estimate (2.3)**: the supremum in time of the `L¹` norm
of the potential, the squared `H¹` norm of the phase field and the weighted squared `L²` norm
of the nutrient, plus the squared `L²(0, T; H¹)` norms of the chemical potential and the
nutrient.

Source: H. Garcke and K. F. Lam, *Discrete Contin. Dyn. Syst.* 37(8) (2017), 4277–4308,
Section 2, the estimate (2.3) (numbering of arXiv:1604.00287v2). -/
noncomputable def estimateLhs (M : Model) (Ω : Set (E 3)) (T : ℝ) (φ sig : ℝ → E 3 → ℝ)
    (Dφ Dmu Dsig : (Fin 3 → ℕ) → ℝ → E 3 → ℝ) : ℝ≥0∞ :=
  (⨆ t ∈ Ioo (0 : ℝ) T, (eLpNorm (fun x => M.Ψ (φ t x)) 1 (volume.restrict Ω) +
      witnessSobolevNorm 1 2 Ω (fun α => Dφ α t) ^ 2 +
      ENNReal.ofReal M.κ * eLpNorm (sig t) 2 (volume.restrict Ω) ^ 2)) +
    bochnerSobolevNorm 1 2 2 Ω T Dmu ^ 2 + bochnerSobolevNorm 1 2 2 Ω T Dsig ^ 2

/-- **The right-hand side of the energy estimate (2.3)**: `1`, the weighted squared `L²` norm
of the initial nutrient excess, the squared `L²(0, T; L²)` norm of the time derivative of the
boundary nutrient weighted by `κ²`, and the squared `L^∞(0, T; L²)` norm of the boundary
nutrient weighted by `κ`.

Source: H. Garcke and K. F. Lam, *Discrete Contin. Dyn. Syst.* 37(8) (2017), 4277–4308,
Section 2, the estimate (2.3) (numbering of arXiv:1604.00287v2). -/
noncomputable def estimateRhs (M : Model) (Ω : Set (E 3)) (T : ℝ) (sigInf : ℝ → E 3 → ℝ)
    (dtSigInf : ℝ → E 3 → ℝ) (σ₀ sigInf0 : E 3 → ℝ) : ℝ≥0∞ :=
  1 + ENNReal.ofReal M.κ * eLpNorm (fun x => σ₀ x - sigInf0 x) 2 (volume.restrict Ω) ^ 2 +
    ENNReal.ofReal (M.κ ^ 2) *
      eLpNorm (fun t => eLpNorm (dtSigInf t) 2 (volume.restrict Ω)) 2
        (volume.restrict (Ioo (0 : ℝ) T)) ^ 2 +
    ENNReal.ofReal M.κ *
      (⨆ t ∈ Ioo (0 : ℝ) T, eLpNorm (sigInf t) 2 (volume.restrict Ω)) ^ 2

/-- **Admissible data** for the problem: the shifted initial phase field is in `H¹₀(Ω)` —
because the Dirichlet datum of `φ` is the constant `-1`, so `φ₀ + 1` has vanishing trace — the
potential of the initial phase field is integrable, the initial nutrient is square integrable,
and the boundary data lie in `L²(0, T; H¹)` with square integrable time derivatives; the
boundary nutrient has an `L²(Ω)` value `sigInf0` at time `0`, which it attains because
`H¹(0, T; L²) ⊆ C⁰([0, T]; L²)`.

Source: H. Garcke and K. F. Lam, *Discrete Contin. Dyn. Syst.* 37(8) (2017), 4277–4308,
Section 2, Assumption 1 (the data) (numbering of arXiv:1604.00287v2). -/
def IsAdmissibleData (M : Model) (Ω : Set (E 3)) (T : ℝ) (muInf sigInf dtSigInf : ℝ → E 3 → ℝ)
    (φ₀ σ₀ sigInf0 : E 3 → ℝ) : Prop :=
  MemH10On Ω (fun x => φ₀ x + 1) ∧ IntegrableOn (fun x => M.Ψ (φ₀ x)) Ω ∧
    MemLp σ₀ 2 (volume.restrict Ω) ∧
    MemLqSobolev 2 1 2 T Ω muInf ∧ MemLqSobolev 2 1 2 T Ω sigInf ∧
    MemH1TimeSobolev 0 T Ω muInf ∧ MemH1TimeSobolev 0 T Ω sigInf ∧
    IsWeakTimeDerivOn T Ω sigInf dtSigInf ∧ MemLp sigInf0 2 (volume.restrict Ω) ∧
    Filter.Tendsto (fun t => eLpNorm (fun x => sigInf t x - sigInf0 x) 2 (volume.restrict Ω))
      (nhdsWithin 0 (Ioi 0)) (nhds 0)

end Domains.Biology.CancerGenomics.CahnHilliardNutrientDirichlet
