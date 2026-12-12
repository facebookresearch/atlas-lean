/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.PoissonDirichlet

/-!
# Equilibrium phase of an immune-controlled tumour: the stationary immune problem

In the size-structured model of a tumour controlled by activated immune cells (the size density
`n(t, z)` of the tumour cells, the concentration `c(t, x)` of the activated immune cells and the
chemoattractant `φ(t, x)` on a bounded domain `Ω`), the equilibrium phase has the size profile of
the Perron eigenfunction of the growth–division equation, with mass `μ₁`, and the stationary
concentration `C` of the immune cells solves, with `Φ` the chemoattractant,

`γ C - ∇·(D ∇C) + μ₁ ∇·(χ C ∇Φ) = μ₁ R`, `C = 0` on `∂Ω`, `-K ΔΦ = σ - |Ω|⁻¹ ∫_Ω σ`,
`K ∇Φ·ν = 0` on `∂Ω`,

with the constraint `∫_Ω δ C = λ`: the death rate of the tumour cells by the immune cells
cancels the intrinsic exponential growth rate `λ` of the tumour.

## Main definitions

* `IsWeakGradientOn`: the weak gradient of a function in `L²`.
* `Model`: the data (domain, constants, source, weights) and its admissibility `Model.Admissible`.
* `Model.IsPotential`: the chemoattractant `Φ`, the weak solution in `H¹(Ω)` of the Neumann problem.
* `Model.IsStationarySolution`: the weak solution `C ∈ H¹₀(Ω)` of the stationary immune problem for
  the mass `μ₁`.
* `Model.killRate`: the death rate `∫_Ω δ C`.

## References

* K. Atsou, S. Khou, F. Anjuère, V. M. Braud and T. Goudon, *Analysis of the equilibrium phase in
  immune-controlled tumors provides hints for designing better strategies for cancer treatment*,
  Frontiers in Oncology 12 (2022), 878827, <https://doi.org/10.3389/fonc.2022.878827>: system
  (1a)–(1e), Section 2.1.1, equations (5)–(8) and Theorem 2.1.
-/

@[expose] public section

namespace Domains.Biology.CancerGenomics.ImmuneControlledTumourEquilibrium

open MeasureTheory Set
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted
  (IsTestFunctionOn IsWeakPartialDerivOn MemH1On MemH10On)

variable {n : ℕ}

/-- `Du` is the **weak gradient** of `u` on `U`: its components are in `L²(U)` and are the weak
partial derivatives of `u` on `U`. -/
def IsWeakGradientOn (U : Set (E n)) (u : E n → ℝ) (Du : Fin n → E n → ℝ) : Prop :=
  ∀ i, MemLp (Du i) 2 (volume.restrict U) ∧ IsWeakPartialDerivOn U i u (Du i)

/-- The data of the stationary immune problem on the domain `Ω ⊆ ℝⁿ`: the death rate `γ`, the
diffusion coefficient `D`, the chemotactic sensitivity `χ` of the activated immune cells and the
constant `K` of the chemoattractant, the activation source `R`, the weight `δ` of the immune killing
rate and the profile `σ` of the chemoattractant source.

Source: Atsou–Khou–Anjuère–Braud–Goudon (2022), system (1a)–(1e) and Section 2.1.1. -/
structure Model (n : ℕ) where
  /-- The domain `Ω`. -/
  Ω : Set (E n)
  /-- The death rate `γ` of the immune cells. -/
  γ : ℝ
  /-- The diffusion coefficient `D`. -/
  D : ℝ
  /-- The chemotactic sensitivity `χ`. -/
  χ : ℝ
  /-- The constant `K` of the chemoattractant equation. -/
  K : ℝ
  /-- The activation source `R` of the immune cells. -/
  R : E n → ℝ
  /-- The weight `δ` of the immune killing rate. -/
  δ : E n → ℝ
  /-- The profile `σ` of the chemoattractant source. -/
  σ : E n → ℝ

/-- The **setting** of the stationary problem: `Ω` is a domain (open, bounded and connected), the
constants `γ`, `D`, `K`, `χ` are positive, and `R`, `δ` and `σ` are in `L²(Ω)`.

Source: Atsou–Khou–Anjuère–Braud–Goudon (2022), Section 1.1 (the constants) and Theorem 2.1 (`R` is
in `L²`). That `δ` and `σ` are in `L²(Ω)` and that `Ω` is connected are assumptions added here; the
connectedness is needed for the nondegeneracy (on a disconnected set the source can vanish on a
component). -/
def Model.Setting (m : Model n) : Prop :=
  IsOpen m.Ω ∧ Bornology.IsBounded m.Ω ∧ IsConnected m.Ω ∧
    0 < m.γ ∧ 0 < m.D ∧ 0 < m.χ ∧ 0 < m.K ∧
    MemLp m.R 2 (volume.restrict m.Ω) ∧ MemLp m.δ 2 (volume.restrict m.Ω) ∧
    MemLp m.σ 2 (volume.restrict m.Ω)

/-- The **admissible data**: the `Model.Setting`, with `R, δ ≥ 0` almost everywhere and neither
`R` nor `δ` almost everywhere zero. The nondegeneracy of `R` and `δ` is the page's addition to the
source's Theorem 2.1, which assumes `R ≥ 0` (and `δ ≥ 0`).

Source: Atsou–Khou–Anjuère–Braud–Goudon (2022), Section 2 and Theorem 2.1. -/
def Model.Admissible (m : Model n) : Prop :=
  m.Setting ∧ (∀ᵐ x ∂volume.restrict m.Ω, 0 ≤ m.R x) ∧ (∀ᵐ x ∂volume.restrict m.Ω, 0 ≤ m.δ x) ∧
    ¬ (∀ᵐ x ∂volume.restrict m.Ω, m.R x = 0) ∧ ¬ (∀ᵐ x ∂volume.restrict m.Ω, m.δ x = 0)

/-- `Φ` is the **chemoattractant**: the weak solution in `H¹(Ω)`, with the weak gradient `DΦ`, of
`-K ΔΦ = σ - |Ω|⁻¹ ∫_Ω σ` with the homogeneous Neumann condition `K ∇Φ·ν = 0`, that is,
`∫_Ω K ∇Φ·∇ψ = ∫_Ω (σ - |Ω|⁻¹ ∫_Ω σ) ψ` for every `ψ ∈ H¹(Ω)`.

Source: Atsou–Khou–Anjuère–Braud–Goudon (2022), equations (1c), (1d) and Section 2.1.1. -/
def Model.IsPotential (m : Model n) (Φ : E n → ℝ) (DΦ : Fin n → E n → ℝ) : Prop :=
  MemH1On m.Ω Φ ∧ IsWeakGradientOn m.Ω Φ DΦ ∧
    ∀ (ψ : E n → ℝ) (Dψ : Fin n → E n → ℝ), MemH1On m.Ω ψ → IsWeakGradientOn m.Ω ψ Dψ →
      ∫ x in m.Ω, m.K * ∑ i, DΦ i x * Dψ i x =
        ∫ x in m.Ω, (m.σ x - (volume m.Ω).toReal⁻¹ * ∫ y in m.Ω, m.σ y) * ψ x

/-- `C` is a **stationary solution** of the immune problem for the tumour mass `μ`, the
chemoattractant having the weak gradient `DΦ`: `C ∈ H¹₀(Ω)` (so `C = 0` on `∂Ω`) and
`∫_Ω (γ C φ + D ∇C·∇φ - μ χ C ∇Φ·∇φ) = μ ∫_Ω R φ` for every `φ ∈ C_c^∞(Ω)`, the weak form of
`γ C - ∇·(D ∇C) + μ ∇·(χ C ∇Φ) = μ R`.

Source: Atsou–Khou–Anjuère–Braud–Goudon (2022), equation (7) of Section 2.1.1. -/
def Model.IsStationarySolution (m : Model n) (DΦ : Fin n → E n → ℝ) (μ : ℝ) (C : E n → ℝ) :
    Prop :=
  MemH10On m.Ω C ∧ ∃ DC : Fin n → E n → ℝ, IsWeakGradientOn m.Ω C DC ∧
    ∀ φ : E n → ℝ, IsTestFunctionOn m.Ω φ →
      ∫ x in m.Ω, (m.γ * C x * φ x + m.D * ∑ i, DC i x * partialDeriv i φ x -
          μ * m.χ * C x * ∑ i, DΦ i x * partialDeriv i φ x) =
        μ * ∫ x in m.Ω, m.R x * φ x

/-- The **death rate** `∫_Ω δ C` of the tumour cells by the immune cells with the concentration
`C`.

Source: Atsou–Khou–Anjuère–Braud–Goudon (2022), Section 2.1.1, the constraint (8). -/
noncomputable def Model.killRate (m : Model n) (C : E n → ℝ) : ℝ :=
  ∫ x in m.Ω, m.δ x * C x

-- If the weight `δ` vanishes almost everywhere, the death rate is zero for every concentration.
theorem Model.killRate_eq_zero_of_delta_ae_zero (m : Model n)
    (h : ∀ᵐ x ∂volume.restrict m.Ω, m.δ x = 0) (C : E n → ℝ) : m.killRate C = 0 := by
  unfold Model.killRate
  refine integral_eq_zero_of_ae ?_
  filter_upwards [h] with x hx
  simp [hx]

end Domains.Biology.CancerGenomics.ImmuneControlledTumourEquilibrium
