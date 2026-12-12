/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.CahnHilliardDarcyChemotaxis
public import MathlibExt.Analysis.PDE.CylinderSobolev

/-!
# Optimal treatment time in a Cahn–Hilliard tumour model

Garcke, Lam and Rocca's optimal control problem with a free treatment time for a Cahn–Hilliard
tumour model with a nutrient and a cytotoxic drug. On a bounded domain `Ω ⊆ ℝ³` with `C³`
boundary and the cylinder `Q = (0, T) × Ω` (time first), the phase field `φ` (`φ = 1` tumour,
`φ = -1` healthy tissue), its chemical potential `μ` and the nutrient concentration `σ` solve

  `∂ₜφ = Δμ + (𝒫 σ - 𝒜 - α u) h(φ)`,  `μ = A Ψ'(φ) - B Δφ`,
  `∂ₜσ = Δσ - 𝒞 σ h(φ) + ℬ (σ_S - σ)`,

with homogeneous Neumann conditions for `φ`, `μ`, `σ` and initial data `φ₀`, `σ₀`, for a drug
concentration `u` (the control). The relaxed cost of a treatment time `τ ∈ [0, T]` is

  `J_r(φ, u, τ) = β_Q/2 ∫₀^τ ∫_Ω |φ - φ_Q|² + β_Ω/(2r) ∫_{τ-r}^τ ∫_Ω |φ - φ_Ω|²
    + β_S/(2r) ∫_{τ-r}^τ ∫_Ω (1 + φ) + β_u/2 ∫₀^T ∫_Ω |u|² + β_T τ`.

This file defines the model and its assumptions (`Model`, `Model.Assumptions`), the admissible
controls (`admissibleControls`), the weak solutions of the state system (`IsWeakSolution`) and the
cost (`CostData`, `cost`), and states the well-posedness of the state system
(`exists_unique_weakSolution`), its Lipschitz dependence on the control
(`weakSolution_lipschitz`) and the existence of an optimal pair of a control and a treatment time
(`exists_optimal_control_and_time`).

## Conventions

* `ℝ³` is `EuclideanSpace ℝ (Fin 3)` with Lebesgue measure. Functions of `(t, x)` are curried,
  `ℝ → ℝ³ → ℝ`, and only their values on `Q` (`CylinderSobolev.cylinder T Ω`) or, for `φ`, on
  `Q̄ = [0, T] × Ω̄` matter.
* Sobolev and Bochner–Sobolev classes are those of `MathlibExt.Analysis.PDE.CylinderSobolev`:
  `MemSobolevOn k 2 Ω` is `Hᵏ(Ω)`, `MemLqSobolev q k 2 T Ω` is `L^q(0, T; Hᵏ(Ω))` and
  `MemH1TimeSobolev 0 T Ω` is `H¹(0, T; L²(Ω))`; the norms `sobolevNorm` and `lqSobolevNorm` are
  sums of the `L²` norms of the weak derivatives, equivalent to the usual Hilbert norms.
  The domain is `CahnHilliardDarcyChemotaxis.IsBoundedC3Domain`, and `∂ₙφ₀ = 0` on `∂Ω` is the weak
  Neumann condition `CylinderSobolev.HasZeroNormalDerivOn`.
* `Ψ'` is `deriv Ψ` and `Ψ''` is `deriv (deriv Ψ)`.
* The weak formulation (2.8) of the source is tested with every `ζ ∈ H¹(Ω)`; the gradients of `ζ`
  and of the slices `φ(t)`, `μ(t)`, `σ(t)` are their first weak partial derivatives on `Ω`, and
  the time derivatives are weak time derivatives on `Q`. Weak derivatives are unique almost
  everywhere, so the identities are required for every choice of them.
* The averaged terms of the cost integrate over `(τ - r, τ) ∩ (0, T)`: the targets are given on
  `Q` only, and the source's existence proof treats these windows inside `(0, T)`. For `τ ≥ r`
  this is the source's `∫_{τ-r}^τ`; for `τ < r` it differs from the source's later extension by
  the initial datum (see `cost`).
* Admissible controls are the measurable functions on `Q` with values in `[0, 1]`, the set the
  source's proofs use (see `admissibleControls`).
* Integrals are Lebesgue integrals, `0` for an integrand that is not integrable; for weak
  solutions and admissible controls all integrands below are integrable.

## References

* H. Garcke, K. F. Lam and E. Rocca, "Optimal control of treatment time in a diffuse interface
  model of tumor growth", *Applied Mathematics & Optimization* 78 (2018), 495–544,
  <https://doi.org/10.1007/s00245-017-9414-4>. Locators follow the preprint arXiv:1608.00488v1:
  system (1.1), the cost (1.2) and problem (P) of Section 1, Assumption 2.1, Theorem 2.1 with
  (2.8) and (2.9), Theorem 2.2, and the existence proof of Section 4.
-/

@[expose] public section

namespace WantedExt.Biology.TreatmentTimeTumourControlWanted

open MeasureTheory Set
open scoped ENNReal ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.CylinderSobolev
open Domains.Biology.CancerGenomics.CahnHilliardDarcyChemotaxis (IsBoundedC3Domain)

/-- **Data of the Cahn–Hilliard–nutrient tumour model.** The constants `A`, `B` of the chemical
potential `μ = A Ψ'(φ) - B Δφ` (related to the interfacial thickness and the surface tension), the
proliferation, apoptosis, consumption and supply rates `𝒫`, `𝒜`, `𝒞`, `ℬ`, the drug kill rate `α`,
the interpolation function `h`, the potential `Ψ`, the vascular nutrient concentration
`σ_S(t, x)`, and the initial data `φ₀`, `σ₀`.

Source: H. Garcke, K. F. Lam and E. Rocca, Appl. Math. Optim. 78 (2018), arXiv:1608.00488v1,
system (1.1). -/
structure Model where
  /-- The coefficient `A` of `Ψ'(φ)` in the chemical potential. -/
  A : ℝ
  /-- The coefficient `B` of `-Δφ` in the chemical potential. -/
  B : ℝ
  /-- The proliferation rate `𝒫`. -/
  prolif : ℝ
  /-- The apoptosis rate `𝒜`. -/
  apoptosis : ℝ
  /-- The nutrient consumption rate `𝒞`. -/
  consumption : ℝ
  /-- The nutrient supply rate `ℬ`. -/
  supply : ℝ
  /-- The drug kill rate `α`. -/
  α : ℝ
  /-- The interpolation function `h`. -/
  h : ℝ → ℝ
  /-- The potential `Ψ`. -/
  Ψ : ℝ → ℝ
  /-- The vascular nutrient concentration `σ_S(t, x)`. -/
  σS : ℝ → E 3 → ℝ
  /-- The initial phase field `φ₀`. -/
  φ₀ : E 3 → ℝ
  /-- The initial nutrient concentration `σ₀`. -/
  σ₀ : E 3 → ℝ

namespace Model

/-- **Assumption 2.1 (A1), (A2) and (A4) of the source, with `A, B > 0`.** On a domain `Ω` and a
horizon `T`:

* `A > 0` and `B > 0`;
* (A1) `φ₀ ∈ H³(Ω)` with `∂ₙφ₀ = 0` on `∂Ω` (weakly), `σ₀ ∈ H¹(Ω)` with `0 ≤ σ₀ ≤ 1` almost
  everywhere in `Ω`, and `σ_S` measurable on `Q` with `0 ≤ σ_S ≤ 1` almost everywhere in `Q`;
* (A2) `h : ℝ → [0, 1]` is `C²` and Lipschitz, `𝒫, 𝒜, 𝒞, ℬ ≥ 0` and `α > 0`;
* (A4) `Ψ : ℝ → [0, ∞)` is `C³` and there are positive constants `k₀, …, k₅` with
  `|Ψ'(s)| ≤ k₀ Ψ(s) + k₁`, `Ψ(s) ≥ k₂ |s| - k₃`, `|Ψ''(s)| ≤ k₄ (1 + s²)` and
  `|Ψ'(s) - Ψ'(t)| ≤ k₅ (1 + s² + t²) |s - t|` for all `s, t`.

The conditions on the targets in (A1) are in `CostData.Assumptions`, and (A3) is
`admissibleControls`.

Source: H. Garcke, K. F. Lam and E. Rocca, Appl. Math. Optim. 78 (2018), arXiv:1608.00488v1,
Section 1 (`A, B` positive) and Assumption 2.1 (A1), (A2), (A4) with (2.4)–(2.7). -/
def Assumptions (M : Model) (Ω : Set (E 3)) (T : ℝ) : Prop :=
  0 < M.A ∧ 0 < M.B ∧
    (MemSobolevOn 3 2 Ω M.φ₀ ∧ HasZeroNormalDerivOn Ω M.φ₀) ∧
    (MemSobolevOn 1 2 Ω M.σ₀ ∧ ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ M.σ₀ x ∧ M.σ₀ x ≤ 1) ∧
    (AEStronglyMeasurable (Function.uncurry M.σS) (volume.restrict (cylinder T Ω)) ∧
      ∀ᵐ p ∂(volume.restrict (cylinder T Ω)), 0 ≤ M.σS p.1 p.2 ∧ M.σS p.1 p.2 ≤ 1) ∧
    (ContDiff ℝ 2 M.h ∧ (∀ s, 0 ≤ M.h s ∧ M.h s ≤ 1) ∧ ∃ L, LipschitzWith L M.h) ∧
    0 ≤ M.prolif ∧ 0 ≤ M.apoptosis ∧ 0 ≤ M.consumption ∧ 0 ≤ M.supply ∧ 0 < M.α ∧
    ContDiff ℝ 3 M.Ψ ∧ (∀ s, 0 ≤ M.Ψ s) ∧
    ∃ k₀ k₁ k₂ k₃ k₄ k₅ : ℝ, 0 < k₀ ∧ 0 < k₁ ∧ 0 < k₂ ∧ 0 < k₃ ∧ 0 < k₄ ∧ 0 < k₅ ∧
      ∀ s t : ℝ, |deriv M.Ψ s| ≤ k₀ * M.Ψ s + k₁ ∧ k₂ * |s| - k₃ ≤ M.Ψ s ∧
        |deriv (deriv M.Ψ) s| ≤ k₄ * (1 + s ^ 2) ∧
        |deriv M.Ψ s - deriv M.Ψ t| ≤ k₅ * (1 + s ^ 2 + t ^ 2) * |s - t|

end Model

/-- **Admissible controls (Assumption 2.1 (A3)).** `𝒰_ad = {u ∈ L^∞(Q) : 0 ≤ u ≤ 1 a.e. in Q}`:
`u` is measurable on `Q` with `0 ≤ u ≤ 1` almost everywhere in `Q`. Assumption 2.1 (A3) writes
`u ∈ L^∞(0, T; L^∞(Ω))`, which its notation paragraph notes is strictly smaller than `L^∞(Q)`; but
the proofs of Theorems 2.1 and 2.2 use only these two properties, and the minimizer obtained in
Section 4, a weak-star limit in `L^∞(Q)`, is shown to lie in this set; the source does not show
that it lies in the smaller one.

Source: H. Garcke, K. F. Lam and E. Rocca, Appl. Math. Optim. 78 (2018), arXiv:1608.00488v1,
Section 2, Notation, Assumption 2.1 (A3), and the proofs of Theorem 2.1 (Section 3) and of
Theorem 2.2 (Section 4). -/
def admissibleControls (Ω : Set (E 3)) (T : ℝ) : Set (ℝ → E 3 → ℝ) :=
  {u | AEStronglyMeasurable (Function.uncurry u) (volume.restrict (cylinder T Ω)) ∧
    ∀ᵐ p ∂(volume.restrict (cylinder T Ω)), 0 ≤ u p.1 p.2 ∧ u p.1 p.2 ≤ 1}

/-- **Initial value through a weak time derivative.** `HasInitialValue T Ω f g f₀` holds if
`f, g ∈ L²(Q)`, `f₀ ∈ L²(Ω)`, and for every smooth compactly supported `ψ : ℝ → ℝ³ → ℝ` whose
support lies in `(-∞, T) × ℝ³`,
`∫_Q f ∂ₜψ + ∫_Q g ψ = -∫_Ω f₀ ψ(0, ·)`.
For `g` the weak time derivative of `f ∈ H¹(0, T; L²(Ω))`, this says `f(0) = f₀`. The test
functions need not vanish at `t = 0` or on `∂Ω`.

Source: H. Garcke, K. F. Lam and E. Rocca, Appl. Math. Optim. 78 (2018), arXiv:1608.00488v1,
Theorem 2.1 (`σ(0) = σ₀`). -/
def HasInitialValue (T : ℝ) (Ω : Set (E 3)) (f g : ℝ → E 3 → ℝ) (f₀ : E 3 → ℝ) : Prop :=
  MemLp (Function.uncurry f) 2 (volume.restrict (cylinder T Ω)) ∧
    MemLp (Function.uncurry g) 2 (volume.restrict (cylinder T Ω)) ∧
    MemLp f₀ 2 (volume.restrict Ω) ∧
    ∀ ψ : ℝ → E 3 → ℝ, ContDiff ℝ ∞ (Function.uncurry ψ) →
      HasCompactSupport (Function.uncurry ψ) → tsupport (Function.uncurry ψ) ⊆ Iio T ×ˢ univ →
        (∫ p in cylinder T Ω, f p.1 p.2 * timeDeriv ψ p.1 p.2) +
            ∫ p in cylinder T Ω, g p.1 p.2 * ψ p.1 p.2 =
          -∫ x in Ω, f₀ x * ψ 0 x

/-- **First weak partial derivatives on `Ω`.** `D i` is the weak partial derivative `∂ᵢf` of
`f` on `Ω` for every `i`, with the multi-index `Pi.single i 1` (`CylinderSobolev.IsWeakDerivOn`).

Source: H. Garcke, K. F. Lam and E. Rocca, Appl. Math. Optim. 78 (2018), arXiv:1608.00488v1,
(2.8) (the gradients `∇μ`, `∇φ`, `∇σ`, `∇ζ`). -/
def IsWeakGradient (Ω : Set (E 3)) (f : E 3 → ℝ) (D : Fin 3 → E 3 → ℝ) : Prop :=
  ∀ i, IsWeakDerivOn Ω (Pi.single i 1) f (D i)

/-- **Weak solution of the state system (Theorem 2.1).** For a control `u`, the triple
`(φ, μ, σ)` is a weak solution of (1.1) on `Q = (0, T) × Ω` when

* `φ ∈ L^∞(0, T; H²(Ω)) ∩ L²(0, T; H³(Ω)) ∩ H¹(0, T; L²(Ω))` and `φ` is continuous on
  `Q̄ = [0, T] × Ω̄`;
* `μ ∈ L²(0, T; H²(Ω)) ∩ L^∞(0, T; L²(Ω))`;
* `σ ∈ L^∞(0, T; H¹(Ω)) ∩ L²(0, T; H²(Ω)) ∩ H¹(0, T; L²(Ω))` and `0 ≤ σ ≤ 1` almost everywhere
  in `Q`;
* `φ(0) = φ₀` almost everywhere in `Ω`, and `σ(0) = σ₀` (`HasInitialValue`) for every weak time
  derivative of `σ`;
* for all weak time derivatives `∂ₜφ`, `∂ₜσ` on `Q`, for almost every `t ∈ (0, T)` and every
  `ζ ∈ H¹(Ω)`, with weak gradients of `ζ`, `φ(t)`, `μ(t)` and `σ(t)` on `Ω`, the identities (2.8)
  hold:
  `∫_Ω (∂ₜφ ζ + ∇μ · ∇ζ - (𝒫 σ - 𝒜 - α u) h(φ) ζ) = 0`,
  `∫_Ω (μ ζ - A Ψ'(φ) ζ - B ∇φ · ∇ζ) = 0`,
  `∫_Ω (∂ₜσ ζ + ∇σ · ∇ζ + (𝒞 h(φ) + ℬ) σ ζ - ℬ σ_S ζ) = 0`.

Testing with every `ζ ∈ H¹(Ω)` encodes the homogeneous Neumann conditions.

Source: H. Garcke, K. F. Lam and E. Rocca, Appl. Math. Optim. 78 (2018), arXiv:1608.00488v1,
system (1.1) and Theorem 2.1 with (2.8). -/
def IsWeakSolution (M : Model) (Ω : Set (E 3)) (T : ℝ) (u φ μ σ : ℝ → E 3 → ℝ) : Prop :=
  (MemLqSobolev ⊤ 2 2 T Ω φ ∧ MemLqSobolev 2 3 2 T Ω φ ∧ MemH1TimeSobolev 0 T Ω φ ∧
    ContinuousOn (Function.uncurry φ) (Icc 0 T ×ˢ closure Ω)) ∧
  (MemLqSobolev 2 2 2 T Ω μ ∧ MemLqSobolev ⊤ 0 2 T Ω μ) ∧
  (MemLqSobolev ⊤ 1 2 T Ω σ ∧ MemLqSobolev 2 2 2 T Ω σ ∧ MemH1TimeSobolev 0 T Ω σ ∧
    ∀ᵐ p ∂(volume.restrict (cylinder T Ω)), 0 ≤ σ p.1 p.2 ∧ σ p.1 p.2 ≤ 1) ∧
  (∀ᵐ x ∂(volume.restrict Ω), φ 0 x = M.φ₀ x) ∧
  (∀ gσ, IsWeakTimeDerivOn T Ω σ gσ → HasInitialValue T Ω σ gσ M.σ₀) ∧
  ∀ gφ gσ, IsWeakTimeDerivOn T Ω φ gφ → IsWeakTimeDerivOn T Ω σ gσ →
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      ∀ (ζ : E 3 → ℝ) (Dζ Dφ Dμ Dσ : Fin 3 → E 3 → ℝ), MemSobolevOn 1 2 Ω ζ →
        IsWeakGradient Ω ζ Dζ → IsWeakGradient Ω (φ t) Dφ → IsWeakGradient Ω (μ t) Dμ →
          IsWeakGradient Ω (σ t) Dσ →
          (∫ x in Ω, (gφ t x * ζ x + ∑ i, Dμ i x * Dζ i x -
              (M.prolif * σ t x - M.apoptosis - M.α * u t x) * M.h (φ t x) * ζ x)) = 0 ∧
          (∫ x in Ω, (μ t x * ζ x - M.A * deriv M.Ψ (φ t x) * ζ x -
              M.B * ∑ i, Dφ i x * Dζ i x)) = 0 ∧
          (∫ x in Ω, (gσ t x * ζ x + ∑ i, Dσ i x * Dζ i x +
              (M.consumption * M.h (φ t x) + M.supply) * σ t x * ζ x -
              M.supply * M.σS t x * ζ x)) = 0

/-- **Well-posedness of the state system (Theorem 2.1).** Let `Ω ⊆ ℝ³` be a bounded domain with
`C³` boundary, `T > 0`, let the model satisfy Assumption 2.1 (`Model.Assumptions`), and let `u`
be an admissible control. Then the state system has a weak solution `(φ, μ, σ)`
(`IsWeakSolution`), and any two weak solutions for `u` agree almost everywhere in `Q`.

Source: H. Garcke, K. F. Lam and E. Rocca, Appl. Math. Optim. 78 (2018), arXiv:1608.00488v1,
Theorem 2.1. -/
theorem_wanted exists_unique_weakSolution {Ω : Set (E 3)} (hΩ : IsBoundedC3Domain Ω) {T : ℝ}
    (hT : 0 < T) {M : Model} (hM : M.Assumptions Ω T) {u : ℝ → E 3 → ℝ}
    (hu : u ∈ admissibleControls Ω T) :
    (∃ φ μ σ, IsWeakSolution M Ω T u φ μ σ) ∧
      ∀ φ₁ μ₁ σ₁ φ₂ μ₂ σ₂, IsWeakSolution M Ω T u φ₁ μ₁ σ₁ →
        IsWeakSolution M Ω T u φ₂ μ₂ σ₂ →
        ∀ᵐ p ∂(volume.restrict (cylinder T Ω)),
          φ₁ p.1 p.2 = φ₂ p.1 p.2 ∧ μ₁ p.1 p.2 = μ₂ p.1 p.2 ∧ σ₁ p.1 p.2 = σ₂ p.1 p.2

/-- **Lipschitz dependence on the control (Theorem 2.1, (2.9)).** Under the assumptions of
`exists_unique_weakSolution`, for every bound `K` there is a constant `C` such that the
following holds. Let `u₁`, `u₂` be admissible controls with weak solutions `(φᵢ, μᵢ, σᵢ)` such
that `|φᵢ| ≤ K` on `Q`, and let `∂ₜσᵢ` be weak time derivatives of `σᵢ`. Then for almost every
`s ∈ (0, T)`,
`‖φ₁(s) - φ₂(s)‖²_{L²(Ω)} + ‖σ₁(s) - σ₂(s)‖²_{H¹(Ω)} + ‖μ₁ - μ₂‖²_{L²((0, s) × Ω)}
  + ‖∂ₜσ₁ - ∂ₜσ₂‖²_{L²((0, s) × Ω)} + ‖φ₁ - φ₂‖²_{L²(0, s; H²(Ω))}
  ≤ C ‖u₁ - u₂‖²_{L²((0, s) × Ω)}`.
The source's constant depends only on `‖φᵢ‖_{L^∞(0, T; L^∞(Ω))}` and the parameters, and its
estimate holds for every `s ∈ (0, T]` for the continuous representatives; here the `H¹(Ω)` and
`L²(0, s; H²(Ω))` norms are `sobolevNorm` and `lqSobolevNorm`, equivalent to the source's.

Source: H. Garcke, K. F. Lam and E. Rocca, Appl. Math. Optim. 78 (2018), arXiv:1608.00488v1,
Theorem 2.1, (2.9). -/
theorem_wanted weakSolution_lipschitz {Ω : Set (E 3)} (hΩ : IsBoundedC3Domain Ω) {T : ℝ}
    (hT : 0 < T) {M : Model} (hM : M.Assumptions Ω T) (K : ℝ) :
    ∃ C : ℝ, ∀ u₁ u₂ φ₁ μ₁ σ₁ φ₂ μ₂ σ₂ g₁ g₂ : ℝ → E 3 → ℝ,
      u₁ ∈ admissibleControls Ω T → u₂ ∈ admissibleControls Ω T →
      IsWeakSolution M Ω T u₁ φ₁ μ₁ σ₁ → IsWeakSolution M Ω T u₂ φ₂ μ₂ σ₂ →
      (∀ p ∈ cylinder T Ω, |φ₁ p.1 p.2| ≤ K ∧ |φ₂ p.1 p.2| ≤ K) →
      IsWeakTimeDerivOn T Ω σ₁ g₁ → IsWeakTimeDerivOn T Ω σ₂ g₂ →
      ∀ᵐ s ∂(volume.restrict (Ioo 0 T)),
        eLpNorm (φ₁ s - φ₂ s) 2 (volume.restrict Ω) ^ 2 + sobolevNorm 1 2 Ω (σ₁ s - σ₂ s) ^ 2 +
            eLpNorm (Function.uncurry (μ₁ - μ₂)) 2 (volume.restrict (cylinder s Ω)) ^ 2 +
            eLpNorm (Function.uncurry (g₁ - g₂)) 2 (volume.restrict (cylinder s Ω)) ^ 2 +
            lqSobolevNorm 2 2 2 s Ω (φ₁ - φ₂) ^ 2 ≤
          ENNReal.ofReal C *
            eLpNorm (Function.uncurry (u₁ - u₂)) 2 (volume.restrict (cylinder s Ω)) ^ 2

/-- **Data of the cost functional.** The window length `r`, the weights `β_Q`, `β_Ω`, `β_S`,
`β_u`, `β_T`, and the targets `φ_Q(t, x)` and `φ_Ω(t, x)`.

Source: H. Garcke, K. F. Lam and E. Rocca, Appl. Math. Optim. 78 (2018), arXiv:1608.00488v1,
Section 1, (1.2). -/
structure CostData where
  /-- The length `r` of the averaging window. -/
  r : ℝ
  /-- The weight `β_Q` of the tracking term. -/
  βQ : ℝ
  /-- The weight `β_Ω` of the averaged end-time tracking term. -/
  βΩ : ℝ
  /-- The weight `β_S` of the averaged tumour-size term. -/
  βS : ℝ
  /-- The weight `β_u` of the control cost. -/
  βu : ℝ
  /-- The weight `β_T` of the treatment time. -/
  βT : ℝ
  /-- The target evolution `φ_Q`. -/
  φQ : ℝ → E 3 → ℝ
  /-- The target distribution `φ_Ω`. -/
  φΩ : ℝ → E 3 → ℝ

namespace CostData

/-- **Assumptions on the cost data.** `r > 0`, `β_u > 0`, `β_T > 0`, `β_Q, β_Ω, β_S ≥ 0`, and
the targets lie in `L²(Q)` (Assumption 2.1 (A1)).

Source: H. Garcke, K. F. Lam and E. Rocca, Appl. Math. Optim. 78 (2018), arXiv:1608.00488v1,
Section 1 (before (1.2)) and Assumption 2.1 (A1). -/
def Assumptions (c : CostData) (Ω : Set (E 3)) (T : ℝ) : Prop :=
  0 < c.r ∧ 0 < c.βu ∧ 0 < c.βT ∧ 0 ≤ c.βQ ∧ 0 ≤ c.βΩ ∧ 0 ≤ c.βS ∧
    MemLp (Function.uncurry c.φQ) 2 (volume.restrict (cylinder T Ω)) ∧
    MemLp (Function.uncurry c.φΩ) 2 (volume.restrict (cylinder T Ω))

end CostData

/-- **The relaxed cost `J_r(φ, u, τ)` (1.2).** For a treatment time `τ`,
`β_Q/2 ∫₀^τ ∫_Ω |φ - φ_Q|² + β_Ω/(2r) ∫_{(τ-r, τ) ∩ (0, T)} ∫_Ω |φ - φ_Ω|²
  + β_S/(2r) ∫_{(τ-r, τ) ∩ (0, T)} ∫_Ω (1 + φ) + β_u/2 ∫₀^T ∫_Ω |u|² + β_T τ`.
The averaged terms relax the end-time terms `β_Ω/2 ∫_Ω |φ(τ) - φ_Ω|²` and
`β_S/2 ∫_Ω (1 + φ(τ))` (the tumour size at the end of the treatment).

For `τ ≥ r` this is (1.2). For `τ < r` the printed window `(τ - r, τ)` reaches below `0`, where
Assumption 2.1 gives neither the state nor the target `φ_Ω`; the averaged terms are then taken over
`(0, τ)` only, still with the factor `1/(2r)`, as in the proof of Theorem 2.2 in Section 4, which
treats the window through the indicator of `[τ - r, τ]` in `L^p(0, T)`. This departs from the
source's later Assumption 2.2 (used for the optimality conditions), which instead extends `φ` by
`φ₀` and `φ_Ω` to `(-r, 0)`. A consequence is that `J_r(φ, u, 0) = β_u/2 ∫_Q |u|²`: the control
`u = 0` with `τ = 0` costs `0`, and it is optimal whenever every cost is nonnegative, for example
when every state satisfies `φ ≥ -1`.

Source: H. Garcke, K. F. Lam and E. Rocca, Appl. Math. Optim. 78 (2018), arXiv:1608.00488v1,
(1.2), (1.3), Section 4 and Assumption 2.2. -/
noncomputable def cost (c : CostData) (Ω : Set (E 3)) (T : ℝ) (φ u : ℝ → E 3 → ℝ) (τ : ℝ) :
    ℝ :=
  c.βQ / 2 * (∫ p in Ioo 0 τ ×ˢ Ω, (φ p.1 p.2 - c.φQ p.1 p.2) ^ 2) +
    c.βΩ / (2 * c.r) * (∫ p in (Ioo (τ - c.r) τ ∩ Ioo 0 T) ×ˢ Ω,
      (φ p.1 p.2 - c.φΩ p.1 p.2) ^ 2) +
    c.βS / (2 * c.r) * (∫ p in (Ioo (τ - c.r) τ ∩ Ioo 0 T) ×ˢ Ω, (1 + φ p.1 p.2)) +
    c.βu / 2 * (∫ p in cylinder T Ω, u p.1 p.2 ^ 2) + c.βT * τ

/-- **Existence of an optimal control and treatment time (Theorem 2.2).** Let `Ω ⊆ ℝ³` be a
bounded domain with `C³` boundary, `T > 0`, and let the model and the cost data satisfy
Assumption 2.1 (`Model.Assumptions`, `CostData.Assumptions`). Then there are an admissible
control `u⋆` (`uStar`), a treatment time `τ⋆ ∈ [0, T]` (`τStar`) and a weak solution
`(φ⋆, μ⋆, σ⋆)` for `u⋆` such that `J_r(φ⋆, u⋆, τ⋆) ≤ J_r(φ, w, s)` for every admissible control
`w`, every `s ∈ [0, T]` and every weak solution `(φ, μ, σ)` for `w`; by
`exists_unique_weakSolution` this is the source's minimization over the pairs `(w, s)` with the
state of `w`. The source notes that `τ⋆ = 0` and `τ⋆ = T` cannot be excluded; with the averaging
windows of `cost` cut to `(0, τ)` for `τ < r`, the pair `w = 0`, `s = 0` has cost `0`.

Source: H. Garcke, K. F. Lam and E. Rocca, Appl. Math. Optim. 78 (2018), arXiv:1608.00488v1,
problem (P) and Theorem 2.2, proved in Section 4. -/
theorem_wanted exists_optimal_control_and_time {Ω : Set (E 3)} (hΩ : IsBoundedC3Domain Ω)
    {T : ℝ} (hT : 0 < T) {M : Model} (hM : M.Assumptions Ω T) {c : CostData}
    (hc : c.Assumptions Ω T) :
    ∃ uStar ∈ admissibleControls Ω T, ∃ τStar ∈ Icc 0 T,
      ∃ φStar μStar σStar : ℝ → E 3 → ℝ, IsWeakSolution M Ω T uStar φStar μStar σStar ∧
        ∀ w ∈ admissibleControls Ω T, ∀ s ∈ Icc 0 T, ∀ φ μ σ : ℝ → E 3 → ℝ,
          IsWeakSolution M Ω T w φ μ σ → cost c Ω T φStar uStar τStar ≤ cost c Ω T φ w s

end WantedExt.Biology.TreatmentTimeTumourControlWanted
