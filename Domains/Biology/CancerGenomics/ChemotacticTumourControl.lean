/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Semicontinuity.Defs
public import MathlibExt.Analysis.PDE.NeumannCylinder
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Optimal control of a chemotactic phase-field tumour model

Colli, Signori and Sprekels' distributed optimal control problem for a viscous
Cahn–Hilliard–reaction–diffusion tumour model with chemotaxis. On a smooth bounded domain
`Ω ⊂ ℝ³`, with `Q = Ω × (0, T)`, the tumour fraction `φ`, chemical potential `μ` and nutrient `σ`
solve, with homogeneous Neumann conditions and initial data `(μ₀, φ₀, σ₀)`,

  `α ∂ₜμ + ∂ₜφ - Δμ = P(φ) (σ + χ (1 - φ) - μ) - 𝕙(φ) u₁`,
  `β ∂ₜφ - Δφ + F'(φ) = μ + χ σ`,
  `∂ₜσ - Δσ = -χ Δφ - P(φ) (σ + χ (1 - φ) - μ) + u₂`,

and the control `u = (u₁, u₂)` minimizes
`J = b₁/2 ∫_Q |φ - φ̂_Q|² + b₂/2 ∫_Ω |φ(T) - φ̂_Ω|² + b₀/2 ∫_Q |u|²` over the box `U_ad`.

This module defines

* `Model`, its data, and `Model.Assumptions`: the smooth bounded domain, `T > 0`, (W1)–(W4),
  (S1)–(S4) and the initial data conditions (2.33)–(2.34) of the source;
* `Model.IsStateSolution`: strong solutions of the state system (1.2)–(1.6);
* `Model.IsAuxLinearSolution`, `Model.IsLinearizedSolution` and `Model.IsBilinearizedSolution`:
  the linear system (4.6)–(4.10) with `λ₁ = 1`, `λ₄ = 0`, the linearized system and the
  bilinearized system (4.78)–(4.84);
* `CostData`, `Model.cost` (the cost (1.1)), `ControlBox`, `Model.admissibleControls` (the box
  (C3)), `Model.controlBall` (the set `U_R` of (2.32)) and the norms `Model.supNorm`,
  `Model.l2NormSq`;
* `Model.IsAdjointSolution`: solutions of the adjoint system (5.4)–(5.8);
* `Model.SatisfiesFirstOrderCondition` (the variational inequality (5.9)), the strongly active sets
  `Model.activeSet₁`, `Model.activeSet₂`, the `τ`-critical cone `Model.criticalCone` of
  (6.7)–(6.9), the second variation `Model.secondVariation` and the coercivity condition
  `Model.IsSecondOrderCoercive` of (6.10);

and proves the algebraic and convexity facts: `U_ad` is convex and nonempty, the cost is
nonnegative and equals its exact second-order Taylor expansion, the critical cone is a convex cone
that grows with `τ`, the second variation is quadratic, and the first-order condition holds
exactly when `ū` is the pointwise projection of `-b₀⁻¹ d` onto the box, which is its
`L²(Q)²`-orthogonal projection onto `U_ad`.

## Conventions

* Space is `ℝ³ = EuclideanSpace ℝ (Fin 3)`; functions on `Q` are plain functions on `ℝ³ × ℝ`.
  `φ` is required to be continuous on `Q̄` (the regularity `φ ∈ C⁰(Q̄)` of the source) and is
  evaluated at `t = T`.
* Weak derivatives are those of `MathlibExt.Analysis.PDE.NeumannCylinder`: a strong solution has
  time derivatives in `L²(Q)` with the initial values, spatial weak partial derivatives in `L²(Q)`
  and Neumann Laplacians in `L²(Q)`, with `μ, σ ∈ L^∞(Q)`, and the equations hold almost
  everywhere in `Q`.
* The singular interval `(r₋, r₊)` has endpoints in `EReal`, so `r₋ = -∞` or `r₊ = +∞` is
  allowed. `F₁` takes values in `[0, +∞]`, `F = F₁ + F₂` is `Model.F`, and `F'`, `F''`, `F⁽³⁾`
  are `deriv` and `iteratedDeriv` of it. A strong solution is required to keep `φ(Q̄)` inside
  `(r₋, r₊)`, the separation property (2.39) of the source.
* Controls are pairs of functions. `L^∞(Q)²` carries the maximum of the two `L^∞` norms
  (`Model.supNorm`), and `‖h‖²_{L²(Q)²} = ∫_Q (h₁² + h₂²)` (`Model.l2NormSq`).

## References

* P. Colli, A. Signori and J. Sprekels, "Second-order analysis of an optimal control problem in
  a phase field tumor growth model with singular potentials and chemotaxis", arXiv:2009.07574
  (2020; v2 2023), Section 1 (problem (1.1)–(1.7)), Section 2 ((2.1), (W1)–(W4), (S1)–(S4),
  (2.32)–(2.39), Theorem 2.3), Section 3 ((C1)–(C3)), Section 4 ((4.6)–(4.10), (4.78)–(4.84)),
  Section 5 ((5.4)–(5.9)) and Section 6 ((6.1)–(6.10)). Published version: ESAIM Control
  Optim. Calc. Var. 27 (2021), paper No. 73, <https://doi.org/10.1051/cocv/2021072>.
-/

open MeasureTheory Set
open scoped ContDiff RealInnerProductSpace ENNReal

@[expose] public section

namespace Domains.Biology.CancerGenomics.ChemotacticTumourControl

open MathlibExt.Analysis.PDE.NeumannCylinder
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (MemH1On)

/-- **Physical space of the chemotactic tumour model.** Euclidean three-space
`ℝ³ = EuclideanSpace ℝ (Fin 3)`, in which the tissue domain `Ω` lies.

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, Section 1 (`Ω ⊂ ℝ³`). -/
abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

/-- **Space-time of the chemotactic tumour model.** Points `(x, t)` of `ℝ³ × ℝ`, with the product
Lebesgue measure.

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, Section 1 (`Q = Ω × (0, T)`). -/
abbrev SpaceTime : Type := Space × ℝ

/-- **Control pairs of the chemotactic tumour model.** A control `u = (u₁, u₂)` is a pair of
functions on space-time: `u₁` is the cytotoxic drug acting through `𝕙(φ)` in the
chemical-potential equation and `u₂` the nutrient supply in the nutrient equation.

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, Section 1, (1.2), (1.4) and
(1.8) (`𝒰 = L^∞(Q)²`). -/
abbrev Control : Type := (SpaceTime → ℝ) × (SpaceTime → ℝ)

/-- **Data of the chemotactic phase-field tumour model.** The domain `Ω ⊆ ℝ³`, the final time
`T`, the relaxation and chemotaxis constants `α`, `β`, `χ`, the proliferation function `P`, the
truncation function `𝕙` (field `h`), the convex part `F₁ : ℝ → [0, +∞]` and the regular part
`F₂` of the double-well potential `F = F₁ + F₂`, the endpoints `r₋, r₊ ∈ [-∞, +∞]` of the interval
on which `F₁` is smooth, and the initial data `μ₀`, `φ₀`, `σ₀`. Their conditions are
`Model.Assumptions`.

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, Section 1, (1.2)–(1.6), and
Section 2, (W1)–(W4), (S1)–(S4), (2.33). -/
structure Model where
  /-- The tissue domain `Ω ⊆ ℝ³`. -/
  Ω : Set Space
  /-- The final time `T`. -/
  T : ℝ
  /-- The parabolic relaxation constant `α` of the chemical-potential equation. -/
  α : ℝ
  /-- The viscosity constant `β` of the Cahn–Hilliard equation. -/
  β : ℝ
  /-- The chemotactic sensitivity `χ`. -/
  χ : ℝ
  /-- The proliferation function `P`. -/
  P : ℝ → ℝ
  /-- The truncation function `𝕙` through which the drug `u₁` acts. -/
  h : ℝ → ℝ
  /-- The convex, possibly singular, part `F₁ : ℝ → [0, +∞]` of the potential. -/
  F₁ : ℝ → ℝ≥0∞
  /-- The regular part `F₂` of the potential. -/
  F₂ : ℝ → ℝ
  /-- The left endpoint `r₋ ∈ [-∞, +∞]` of the interval on which `F₁` is smooth. -/
  rMinus : EReal
  /-- The right endpoint `r₊ ∈ [-∞, +∞]` of the interval on which `F₁` is smooth. -/
  rPlus : EReal
  /-- The initial chemical potential `μ₀`. -/
  μ₀ : Space → ℝ
  /-- The initial tumour fraction `φ₀`. -/
  φ₀ : Space → ℝ
  /-- The initial nutrient concentration `σ₀`. -/
  σ₀ : Space → ℝ

namespace Model

variable (M : Model)

/-- **Space-time cylinder of the tumour model.** `Q = Ω × (0, T)`.

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, Section 1. -/
def Q : Set SpaceTime := cylinder M.Ω M.T

/-- **Interval of smoothness of the potential.** The open interval
`(r₋, r₊) = {r ∈ ℝ | r₋ < r < r₊}`, with `r₋, r₊ ∈ [-∞, +∞]`.

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, Section 2, (S2). -/
def interval : Set ℝ := {r | M.rMinus < (r : EReal) ∧ (r : EReal) < M.rPlus}

/-- **Real-valued double-well potential.** `F(r) = F₁(r) + F₂(r)`, where `F₁(r) ∈ [0, +∞]` is read
as a real number by `ENNReal.toReal`, so the value `+∞` is read as `0`.

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, Section 2, (W2) and (S1). -/
noncomputable def F (r : ℝ) : ℝ := (M.F₁ r).toReal + M.F₂ r

/-- **Proliferation coupling of the tumour model.** `σ + χ (1 - φ) - μ`, the factor multiplying
`P(φ)` in the chemical-potential and nutrient equations.

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, (1.2) and (1.4). -/
def coupling (μ φ σ : ℝ) : ℝ := σ + M.χ * (1 - φ) - μ

/-- **Assumptions of the chemotactic tumour control problem.** `Ω ⊂ ℝ³` is a smooth bounded
domain and `T > 0`; (W1) `α, β, χ > 0`; (W2), (S1) `F₁ : ℝ → [0, +∞]` is convex and lower
semicontinuous with `F₁(0) = 0`, and `F₂ ∈ C⁵(ℝ)` (`C¹` in (W2)) has a Lipschitz derivative; (S2)
`-∞ ≤ r₋ < 0 < r₊ ≤ +∞` and `F₁` is finite and `C⁵` on `(r₋, r₊)`; (S3) `F'(r) → +∞` as `r → r₊`
and `F'(r) → -∞` as `r → r₋` within `(r₋, r₊)`; (W3), (W4) `P` and `𝕙` are nonnegative, bounded
and Lipschitz; (S4) `P, 𝕙 ∈ C³(ℝ)` with `P⁽ᵏ⁾, 𝕙⁽ᵏ⁾` bounded for `k ≤ 3` (`W^{3,∞}(ℝ)`) and
`𝕙 > 0` on `(r₋, r₊)`; (2.33) `μ₀, σ₀ ∈ H¹(Ω) ∩ L^∞(Ω)` (`MemH1On`) and `φ₀ ∈ W₀`
(`MemNeumannH2`); (2.34) `φ₀` is continuous on `Ω̄` with `φ₀(Ω̄) ⊆ (r₋, r₊)`. Convexity of `F₁` is
`F₁(a x + b y) ≤ a F₁(x) + b F₁(y)` for `a, b ≥ 0`, `a + b = 1`, with `0 · ∞ = 0`.

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, Section 1 and Section 2, (W1)–(W4),
(S1)–(S4), (2.33)–(2.34). -/
structure Assumptions : Prop where
  /-- `Ω` is a smooth bounded domain of `ℝ³`. -/
  domain : IsSmoothBoundedDomain M.Ω
  /-- The final time is positive. -/
  T_pos : 0 < M.T
  /-- (W1) `α > 0`. -/
  α_pos : 0 < M.α
  /-- (W1) `β > 0`. -/
  β_pos : 0 < M.β
  /-- (W1) `χ > 0`. -/
  χ_pos : 0 < M.χ
  /-- (S1) `F₁` is convex. -/
  F₁_convex : ∀ x y a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
    M.F₁ (a * x + b * y) ≤ ENNReal.ofReal a * M.F₁ x + ENNReal.ofReal b * M.F₁ y
  /-- (S1) `F₁` is lower semicontinuous. -/
  F₁_lsc : LowerSemicontinuous M.F₁
  /-- (S1) `F₁(0) = 0`. -/
  F₁_zero : M.F₁ 0 = 0
  /-- (S1) `F₂ ∈ C⁵(ℝ)`. -/
  F₂_contDiff : ContDiff ℝ 5 M.F₂
  /-- (S1) `F₂'` is Lipschitz on `ℝ`. -/
  F₂_deriv_lipschitz : ∃ K, LipschitzWith K (deriv M.F₂)
  /-- (S2) `r₋ < 0`. -/
  rMinus_neg : M.rMinus < 0
  /-- (S2) `0 < r₊`. -/
  rPlus_pos : 0 < M.rPlus
  /-- (S2) `F₁` is finite on `(r₋, r₊)`. -/
  F₁_ne_top : ∀ r ∈ M.interval, M.F₁ r ≠ ⊤
  /-- (S2) `F₁` is `C⁵` on `(r₋, r₊)`. -/
  F₁_contDiffOn : ContDiffOn ℝ 5 (fun r => (M.F₁ r).toReal) M.interval
  /-- (S3) `F'(r) → +∞` as `r → r₊` within `(r₋, r₊)`. -/
  deriv_F_upper : ∀ C : ℝ, ∃ b ∈ M.interval, ∀ r ∈ M.interval, b ≤ r → C ≤ deriv M.F r
  /-- (S3) `F'(r) → -∞` as `r → r₋` within `(r₋, r₊)`. -/
  deriv_F_lower : ∀ C : ℝ, ∃ a ∈ M.interval, ∀ r ∈ M.interval, r ≤ a → deriv M.F r ≤ C
  /-- (W3) `P ≥ 0`. -/
  P_nonneg : ∀ r, 0 ≤ M.P r
  /-- (S4) `P ∈ C³(ℝ)`. -/
  P_contDiff : ContDiff ℝ 3 M.P
  /-- (S4) `P, P', P'', P⁽³⁾` are bounded. -/
  P_bounded : ∀ k ≤ 3, ∃ C : ℝ, ∀ r, |iteratedDeriv k M.P r| ≤ C
  /-- (W3) `P` is Lipschitz. -/
  P_lipschitz : ∃ K, LipschitzWith K M.P
  /-- (W4) `𝕙 ≥ 0`. -/
  h_nonneg : ∀ r, 0 ≤ M.h r
  /-- (S4) `𝕙 ∈ C³(ℝ)`. -/
  h_contDiff : ContDiff ℝ 3 M.h
  /-- (S4) `𝕙, 𝕙', 𝕙'', 𝕙⁽³⁾` are bounded. -/
  h_bounded : ∀ k ≤ 3, ∃ C : ℝ, ∀ r, |iteratedDeriv k M.h r| ≤ C
  /-- (W4) `𝕙` is Lipschitz. -/
  h_lipschitz : ∃ K, LipschitzWith K M.h
  /-- (S4) `𝕙 > 0` on `(r₋, r₊)`. -/
  h_pos : ∀ r ∈ M.interval, 0 < M.h r
  /-- (2.33) `μ₀ ∈ H¹(Ω)`. -/
  μ₀_memH1 : MemH1On M.Ω M.μ₀
  /-- (2.33) `μ₀ ∈ L^∞(Ω)`. -/
  μ₀_bdd : MemLp M.μ₀ ⊤ (volume.restrict M.Ω)
  /-- (2.33) `σ₀ ∈ H¹(Ω)`. -/
  σ₀_memH1 : MemH1On M.Ω M.σ₀
  /-- (2.33) `σ₀ ∈ L^∞(Ω)`. -/
  σ₀_bdd : MemLp M.σ₀ ⊤ (volume.restrict M.Ω)
  /-- (2.33) `φ₀ ∈ W₀`. -/
  φ₀_memW0 : MemNeumannH2 M.Ω M.φ₀
  /-- (2.34) `φ₀` is continuous on `Ω̄`. -/
  φ₀_continuousOn : ContinuousOn M.φ₀ (closure M.Ω)
  /-- (2.34) `φ₀(Ω̄) ⊆ (r₋, r₊)`. -/
  φ₀_mem : ∀ x ∈ closure M.Ω, M.φ₀ x ∈ M.interval

/-- **Strong solution of the chemotactic tumour state system.** `(μ, φ, σ)` is a strong solution
for the control `u = (u₁, u₂)` if there are time derivatives `μₜ, φₜ, σₜ`, spatial weak partial
derivatives and Neumann Laplacians `Lμ, Lφ, Lσ` (`HasWeakTimeDerivInitial` with the initial data
`μ₀, φ₀, σ₀`, `HasNeumannLaplacian`) such that almost everywhere in `Q`
`α μₜ + φₜ - Lμ = P(φ) (σ + χ (1 - φ) - μ) - 𝕙(φ) u₁`,
`β φₜ - Lφ + F'(φ) = μ + χ σ`,
`σₜ - Lσ = -χ Lφ - P(φ) (σ + χ (1 - φ) - μ) + u₂`,
and moreover `μ, σ ∈ L^∞(Q)`, `φ` is continuous on `Q̄` and `φ(Q̄) ⊆ (r₋, r₊)`. The
homogeneous Neumann conditions (1.5) enter through the Neumann identity of
`HasNeumannLaplacian`.

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, (1.2)–(1.6), and Theorem 2.3,
(2.35)–(2.37) and (2.39). -/
def IsStateSolution (u : Control) (μ φ σ : SpaceTime → ℝ) : Prop :=
  (∃ μt φt σt Lμ Lφ Lσ : SpaceTime → ℝ, ∃ Dμ Dφ Dσ : Fin 3 → SpaceTime → ℝ,
    HasWeakTimeDerivInitial M.Ω M.T μ μt M.μ₀ ∧ HasWeakTimeDerivInitial M.Ω M.T φ φt M.φ₀ ∧
    HasWeakTimeDerivInitial M.Ω M.T σ σt M.σ₀ ∧ HasNeumannLaplacian M.Ω M.T μ Dμ Lμ ∧
    HasNeumannLaplacian M.Ω M.T φ Dφ Lφ ∧ HasNeumannLaplacian M.Ω M.T σ Dσ Lσ ∧
    ∀ᵐ z ∂(volume.restrict M.Q),
      M.α * μt z + φt z - Lμ z = M.P (φ z) * M.coupling (μ z) (φ z) (σ z) - M.h (φ z) * u.1 z ∧
      M.β * φt z - Lφ z + deriv M.F (φ z) = μ z + M.χ * σ z ∧
      σt z - Lσ z = -M.χ * Lφ z - M.P (φ z) * M.coupling (μ z) (φ z) (σ z) + u.2 z) ∧
  MemLp μ ⊤ (volume.restrict M.Q) ∧ MemLp σ ⊤ (volume.restrict M.Q) ∧
  ContinuousOn φ (closure M.Q) ∧ ∀ z ∈ closure M.Q, φ z ∈ M.interval

/-- **Linear system around a state of the tumour model.** For a control `ū` with state
`(μ̄, φ̄, σ̄)` and sources `f₁, f₂, f₃`, `(μ, φ, σ)` solves the linear system if it has time
derivatives with zero initial values and Neumann Laplacians `Lμ, Lφ, Lσ` in `L²(Q)` such that
almost everywhere in `Q`
`α μₜ + φₜ - Lμ = P(φ̄)(σ - χ φ - μ) + P'(φ̄)(σ̄ + χ(1 - φ̄) - μ̄) φ - 𝕙'(φ̄) ū₁ φ + f₁`,
`β φₜ - Lφ - μ = χ σ - F''(φ̄) φ + f₂`,
`σₜ - Lσ + χ Lφ = -P(φ̄)(σ - χ φ - μ) - P'(φ̄)(σ̄ + χ(1 - φ̄) - μ̄) φ + f₃`.
It encodes the source's system (4.6)–(4.10) with `λ₁ = 1`, `λ₄ = 0` and the sources
`-λ₂ 𝕙(φ̄) h₁ + λ₃ f₁`, `λ₃ f₂`, `λ₂ h₂ + λ₃ f₃` written as `f₁, f₂, f₃`.

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, Section 4, (4.6)–(4.10) and
Lemma 4.1. -/
def IsAuxLinearSolution (ū : Control) (μb φb σb f₁ f₂ f₃ μ φ σ : SpaceTime → ℝ) : Prop :=
  ∃ μt φt σt Lμ Lφ Lσ : SpaceTime → ℝ, ∃ Dμ Dφ Dσ : Fin 3 → SpaceTime → ℝ,
    HasWeakTimeDerivInitial M.Ω M.T μ μt 0 ∧ HasWeakTimeDerivInitial M.Ω M.T φ φt 0 ∧
    HasWeakTimeDerivInitial M.Ω M.T σ σt 0 ∧ HasNeumannLaplacian M.Ω M.T μ Dμ Lμ ∧
    HasNeumannLaplacian M.Ω M.T φ Dφ Lφ ∧ HasNeumannLaplacian M.Ω M.T σ Dσ Lσ ∧
    ∀ᵐ z ∂(volume.restrict M.Q),
      M.α * μt z + φt z - Lμ z = M.P (φb z) * (σ z - M.χ * φ z - μ z) +
        deriv M.P (φb z) * M.coupling (μb z) (φb z) (σb z) * φ z - deriv M.h (φb z) * ū.1 z * φ z +
        f₁ z ∧
      M.β * φt z - Lφ z - μ z = M.χ * σ z - iteratedDeriv 2 M.F (φb z) * φ z + f₂ z ∧
      σt z - Lσ z + M.χ * Lφ z = -(M.P (φb z) * (σ z - M.χ * φ z - μ z)) -
        deriv M.P (φb z) * M.coupling (μb z) (φb z) (σb z) * φ z + f₃ z

/-- **Linearized tumour state system.** `(η, ξ, θ)` solves the linearized system at the control
`ū` with state `(μ̄, φ̄, σ̄)` in the direction `k = (k₁, k₂)` if it solves the linear system
`IsAuxLinearSolution` with sources `f₁ = -𝕙(φ̄) k₁`, `f₂ = 0`, `f₃ = k₂` (the case
`λ₁ = λ₂ = 1`, `λ₃ = λ₄ = 0` of (4.6)–(4.10)).

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, Section 4, (4.6)–(4.10) and
Theorem 4.4. -/
def IsLinearizedSolution (ū : Control) (μb φb σb : SpaceTime → ℝ) (k : Control)
    (η ξ θ : SpaceTime → ℝ) : Prop :=
  M.IsAuxLinearSolution ū μb φb σb (fun z => -M.h (φb z) * k.1 z) 0 k.2 η ξ θ

/-- **Bilinearized tumour state system.** Given linearized solutions `(ηʰ, ξʰ, θʰ)` and
`(ηᵏ, ξᵏ, θᵏ)` at `ū` in directions `h` and `k`, `(ν, ψ, ρ)` solves the bilinearized system if
it solves the linear system `IsAuxLinearSolution` with sources
`f₁ = P'(φ̄) ξᵏ (θʰ - χ ξʰ - ηʰ) + P''(φ̄) ξᵏ ξʰ (σ̄ + χ(1 - φ̄) - μ̄)
 + P'(φ̄) ξʰ (θᵏ - χ ξᵏ - ηᵏ) - 𝕙''(φ̄) ξᵏ ξʰ ū₁ - 𝕙'(φ̄) ξʰ k₁ - 𝕙'(φ̄) ξᵏ h₁`,
`f₂ = -F⁽³⁾(φ̄) ξʰ ξᵏ` and
`f₃ = -(P'(φ̄) ξᵏ (θʰ - χ ξʰ - ηʰ) + P''(φ̄) ξᵏ ξʰ (σ̄ + χ(1 - φ̄) - μ̄)
 + P'(φ̄) ξʰ (θᵏ - χ ξᵏ - ηᵏ))`,
which is (4.78)–(4.84) (the case `λ₁ = λ₃ = 1`, `λ₂ = λ₄ = 0` of (4.6)–(4.10)).

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, Section 4, (4.78)–(4.84) and
Theorems 4.7–4.8. -/
def IsBilinearizedSolution (ū : Control) (μb φb σb : SpaceTime → ℝ) (h k : Control)
    (ηh ξh θh ηk ξk θk ν ψ ρ : SpaceTime → ℝ) : Prop :=
  M.IsAuxLinearSolution ū μb φb σb
    (fun z => deriv M.P (φb z) * ξk z * (θh z - M.χ * ξh z - ηh z) +
      iteratedDeriv 2 M.P (φb z) * ξk z * ξh z * M.coupling (μb z) (φb z) (σb z) +
      deriv M.P (φb z) * ξh z * (θk z - M.χ * ξk z - ηk z) -
      iteratedDeriv 2 M.h (φb z) * ξk z * ξh z * ū.1 z - deriv M.h (φb z) * ξh z * k.1 z -
      deriv M.h (φb z) * ξk z * h.1 z)
    (fun z => -(iteratedDeriv 3 M.F (φb z) * ξh z * ξk z))
    (fun z => -(deriv M.P (φb z) * ξk z * (θh z - M.χ * ξh z - ηh z) +
      iteratedDeriv 2 M.P (φb z) * ξk z * ξh z * M.coupling (μb z) (φb z) (σb z) +
      deriv M.P (φb z) * ξh z * (θk z - M.χ * ξk z - ηk z)))
    ν ψ ρ

end Model

/-- **Cost data of the tumour control problem.** The weights `b₀`, `b₁`, `b₂` and the targets
`φ̂_Q` on `Q` (field `targetQ`) and `φ̂_Ω` on `Ω` (field `targetΩ`) of the cost (1.1). Their
conditions are `CostData.Assumptions`.

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, (1.1) and (C1)–(C2). -/
structure CostData where
  /-- The control weight `b₀`. -/
  b₀ : ℝ
  /-- The weight `b₁` of the tracking term on `Q`. -/
  b₁ : ℝ
  /-- The weight `b₂` of the final-time term. -/
  b₂ : ℝ
  /-- The target `φ̂_Q` on `Q`. -/
  targetQ : SpaceTime → ℝ
  /-- The target `φ̂_Ω` at the final time. -/
  targetΩ : Space → ℝ

/-- **Assumptions on the cost data.** (C1) `b₁, b₂ ≥ 0` and `b₀ > 0`; (C2) `φ̂_Q ∈ L²(Q)` and
`φ̂_Ω ∈ L²(Ω)`.

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, Section 3, (C1)–(C2). -/
structure CostData.Assumptions (M : Model) (c : CostData) : Prop where
  /-- (C1) `b₀ > 0`. -/
  b₀_pos : 0 < c.b₀
  /-- (C1) `b₁ ≥ 0`. -/
  b₁_nonneg : 0 ≤ c.b₁
  /-- (C1) `b₂ ≥ 0`. -/
  b₂_nonneg : 0 ≤ c.b₂
  /-- (C2) `φ̂_Q ∈ L²(Q)`. -/
  targetQ_memLp : MemLp c.targetQ 2 (volume.restrict M.Q)
  /-- (C2) `φ̂_Ω ∈ L²(Ω)`. -/
  targetΩ_memLp : MemLp c.targetΩ 2 (volume.restrict M.Ω)

/-- **Box of control bounds.** Lower bounds `u̲ = (u̲₁, u̲₂)` and upper bounds `û = (û₁, û₂)` of
the admissible controls. Their conditions are `ControlBox.Assumptions`.

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, Section 3, (C3). -/
structure ControlBox where
  /-- The lower bounds `u̲ = (u̲₁, u̲₂)`. -/
  lower : Control
  /-- The upper bounds `û = (û₁, û₂)`. -/
  upper : Control

/-- **Assumptions on the control box.** (C3) `u̲ᵢ, ûᵢ ∈ L^∞(Q)` and `u̲ᵢ ≤ ûᵢ` almost everywhere in
`Q`, for `i = 1, 2`.

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, Section 3, (C3). -/
structure ControlBox.Assumptions (M : Model) (B : ControlBox) : Prop where
  /-- `u̲₁ ∈ L^∞(Q)`. -/
  lower₁ : MemLp B.lower.1 ⊤ (volume.restrict M.Q)
  /-- `u̲₂ ∈ L^∞(Q)`. -/
  lower₂ : MemLp B.lower.2 ⊤ (volume.restrict M.Q)
  /-- `û₁ ∈ L^∞(Q)`. -/
  upper₁ : MemLp B.upper.1 ⊤ (volume.restrict M.Q)
  /-- `û₂ ∈ L^∞(Q)`. -/
  upper₂ : MemLp B.upper.2 ⊤ (volume.restrict M.Q)
  /-- `u̲ᵢ ≤ ûᵢ` almost everywhere in `Q`. -/
  le : ∀ᵐ z ∂(volume.restrict M.Q), B.lower.1 z ≤ B.upper.1 z ∧ B.lower.2 z ≤ B.upper.2 z

namespace Model

variable (M : Model)

/-- **Cost functional of the tumour control problem.** For the tumour fraction `φ` and the
control `u`,
`J(φ, u) = b₁/2 ∫_Q (φ - φ̂_Q)² + b₂/2 ∫_Ω (φ(·, T) - φ̂_Ω)² + b₀/2 ∫_Q (u₁² + u₂²)`.
The cost (1.1) depends on the state `(μ, φ, σ)` only through `φ`.

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, (1.1). -/
noncomputable def cost (c : CostData) (φ : SpaceTime → ℝ) (u : Control) : ℝ :=
  c.b₁ / 2 * (∫ z in M.Q, (φ z - c.targetQ z) ^ 2) +
    c.b₂ / 2 * (∫ x in M.Ω, (φ (x, M.T) - c.targetΩ x) ^ 2) +
      c.b₀ / 2 * ∫ z in M.Q, (u.1 z ^ 2 + u.2 z ^ 2)

/-- **Admissible controls of the tumour model.** `U_ad`, the controls `u ∈ L^∞(Q)²` with
`u̲ᵢ ≤ uᵢ ≤ ûᵢ` almost everywhere in `Q`, `i = 1, 2`.

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, Section 3, (C3). -/
def admissibleControls (B : ControlBox) : Set Control :=
  {u | MemLp u.1 ⊤ (volume.restrict M.Q) ∧ MemLp u.2 ⊤ (volume.restrict M.Q) ∧
    ∀ᵐ z ∂(volume.restrict M.Q), (B.lower.1 z ≤ u.1 z ∧ u.1 z ≤ B.upper.1 z) ∧
      (B.lower.2 z ≤ u.2 z ∧ u.2 z ≤ B.upper.2 z)}

/-- **Sup norm of a control pair.** `‖u‖_{L^∞(Q)²} = max(‖u₁‖_{L^∞(Q)}, ‖u₂‖_{L^∞(Q)})`, in
`[0, +∞]`.

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, (1.8) and (2.32). -/
noncomputable def supNorm (u : Control) : ℝ≥0∞ :=
  max (eLpNorm u.1 ⊤ (volume.restrict M.Q)) (eLpNorm u.2 ⊤ (volume.restrict M.Q))

/-- **Open control ball `U_R`.** The controls `u ∈ L^∞(Q)²` with `‖u‖_{L^∞(Q)²} < R`.

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, (2.32). -/
def controlBall (R : ℝ) : Set Control :=
  {u | MemLp u.1 ⊤ (volume.restrict M.Q) ∧ MemLp u.2 ⊤ (volume.restrict M.Q) ∧
    M.supNorm u < ENNReal.ofReal R}

/-- **Squared `L²(Q)²` norm of a control pair.** `‖h‖²_{L²(Q)²} = ∫_Q (h₁² + h₂²)`.

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, (6.1) and (6.10). -/
noncomputable def l2NormSq (k : Control) : ℝ := ∫ z in M.Q, (k.1 z ^ 2 + k.2 z ^ 2)

/-- **Adjoint system of the tumour control problem.** For a control `ū` with state
`(μ̄, φ̄, σ̄)`, `(p, q, r)` solves the adjoint system (5.4)–(5.8) if: `p, r ∈ L^∞(Q)` have time
derivatives `pₜ, rₜ` with zero terminal values (`α p(T) = 0`, `r(T) = 0`) and Neumann Laplacians
`Lp, Lr` with spatial weak partial derivatives `Dᵢp, Dᵢr`; `q` has spatial weak partial derivatives
`Dᵢq` and
`q ∈ L^∞(0, T; L²(Ω))`; almost everywhere in `Q`
`-α pₜ - Lp - q + P(φ̄)(p - r) = 0` and `-rₜ - Lr - χ q - P(φ̄)(p - r) = 0`; and (5.4) with
`(p + β q)(T) = b₂ (φ̄(T) - φ̂_Ω)` holds weakly: for every space-time test function `ψ` supported
in `ℝ³ × (0, ∞)`, with `∂ᵢψ(z) = Dψ(z)(eᵢ, 0)` and `∂ₜψ(z) = Dψ(z)(0, 1)`,
`∫_Q (p + β q) ∂ₜψ + ∫_Q ∑ᵢ Dᵢq ∂ᵢψ - χ ∫_Q ∑ᵢ Dᵢr ∂ᵢψ + ∫_Q c ψ
  = b₁ ∫_Q (φ̄ - φ̂_Q) ψ + b₂ ∫_Ω (φ̄(·, T) - φ̂_Ω) ψ(·, T)`,
with `c = F''(φ̄) q + 𝕙'(φ̄) ū₁ p - P'(φ̄)(σ̄ + χ(1 - φ̄) - μ̄)(p - r) + χ P(φ̄)(p - r)`.

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, Section 5, (5.4)–(5.8) and
Theorem 5.2 (the weak form of the first equation). -/
def IsAdjointSolution (c : CostData) (ū : Control) (μb φb σb p q r : SpaceTime → ℝ) : Prop :=
  (∃ pt rt Lp Lr : SpaceTime → ℝ, ∃ Dp Dq Dr : Fin 3 → SpaceTime → ℝ,
    HasWeakTimeDerivTerminal M.Ω M.T p pt 0 ∧ HasWeakTimeDerivTerminal M.Ω M.T r rt 0 ∧
    HasNeumannLaplacian M.Ω M.T p Dp Lp ∧ HasNeumannLaplacian M.Ω M.T r Dr Lr ∧
    HasWeakSpatialPartials M.Ω M.T q Dq ∧
    (∀ ψ : SpaceTime → ℝ, IsSpaceTimeTestFunction (univ ×ˢ Ioi 0) ψ →
      (∫ z in M.Q, (p z + M.β * q z) * fderiv ℝ ψ z (0, 1)) +
          (∫ z in M.Q, ∑ i, Dq i z * fderiv ℝ ψ z (EuclideanSpace.single i 1, 0)) -
          M.χ * (∫ z in M.Q, ∑ i, Dr i z * fderiv ℝ ψ z (EuclideanSpace.single i 1, 0)) +
          (∫ z in M.Q, (iteratedDeriv 2 M.F (φb z) * q z + deriv M.h (φb z) * ū.1 z * p z -
            deriv M.P (φb z) * M.coupling (μb z) (φb z) (σb z) * (p z - r z) +
            M.χ * M.P (φb z) * (p z - r z)) * ψ z) =
        c.b₁ * (∫ z in M.Q, (φb z - c.targetQ z) * ψ z) +
          c.b₂ * ∫ x in M.Ω, (φb (x, M.T) - c.targetΩ x) * ψ (x, M.T)) ∧
    ∀ᵐ z ∂(volume.restrict M.Q),
      -M.α * pt z - Lp z - q z + M.P (φb z) * (p z - r z) = 0 ∧
      -rt z - Lr z - M.χ * q z - M.P (φb z) * (p z - r z) = 0) ∧
  MemLp p ⊤ (volume.restrict M.Q) ∧ MemLp r ⊤ (volume.restrict M.Q) ∧
  ∃ C : ℝ, ∀ᵐ t ∂(volume.restrict (Ioo 0 M.T)), ∫ x in M.Ω, q (x, t) ^ 2 ≤ C

/-- **Variational inequality over the control box.** For a weight `b₀`, a direction field
`d = (d₁, d₂)` and a control `ū`,
`∫_Q ((d₁ + b₀ ū₁)(u₁ - ū₁) + (d₂ + b₀ ū₂)(u₂ - ū₂)) ≥ 0` for every `u ∈ U_ad`.

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, Theorem 5.4, (5.9). -/
def SatisfiesVariationalInequality (b₀ : ℝ) (B : ControlBox) (d ū : Control) : Prop :=
  ∀ u ∈ M.admissibleControls B, 0 ≤ ∫ z in M.Q,
    ((d.1 z + b₀ * ū.1 z) * (u.1 z - ū.1 z) + (d.2 z + b₀ * ū.2 z) * (u.2 z - ū.2 z))

/-- **Reduced gradient direction of the tumour control problem.** `d = (-𝕙(φ̄) p, r)`, built from
the state component `φ̄` and the adjoint components `p`, `r`.

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, Theorem 5.4. -/
def firstOrderDirection (φb p r : SpaceTime → ℝ) : Control := (fun z => -M.h (φb z) * p z, r)

/-- **First-order optimality condition of the tumour control problem.** With
`d = (-𝕙(φ̄) p, r)`, `∫_Q (d + b₀ ū) · (u - ū) ≥ 0` for every `u ∈ U_ad`.

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, Theorem 5.4, (5.9). -/
def SatisfiesFirstOrderCondition (c : CostData) (B : ControlBox) (ū : Control)
    (φb p r : SpaceTime → ℝ) : Prop :=
  M.SatisfiesVariationalInequality c.b₀ B (M.firstOrderDirection φb p r) ū

/-- **First strongly active set.** `A¹_τ(ū) = {(x, t) | |-𝕙(φ̄) p + b₀ ū₁| > τ}`.

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, Section 6 (before (6.7)). -/
def activeSet₁ (c : CostData) (ū : Control) (φb p : SpaceTime → ℝ) (τ : ℝ) : Set SpaceTime :=
  {z | τ < |-M.h (φb z) * p z + c.b₀ * ū.1 z|}

/-- **Second strongly active set.** `A²_τ(ū) = {(x, t) | |r + b₀ ū₂| > τ}`.

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, Section 6 (before (6.7)). -/
def activeSet₂ (c : CostData) (ū : Control) (r : SpaceTime → ℝ) (τ : ℝ) : Set SpaceTime :=
  {z | τ < |r z + c.b₀ * ū.2 z|}

/-- **`τ`-critical cone of the tumour control problem.** `C_τ(ū)`, the directions
`k = (k₁, k₂) ∈ L^∞(Q)²` such that almost everywhere in `Q`, for `i = 1, 2`: `kᵢ = 0` on `Aⁱ_τ`;
`kᵢ ≥ 0` where `ūᵢ = u̲ᵢ` outside `Aⁱ_τ`; `kᵢ ≤ 0` where `ūᵢ = ûᵢ` outside `Aⁱ_τ`.

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, Section 6, (6.7)–(6.9). -/
def criticalCone (c : CostData) (B : ControlBox) (ū : Control) (φb p r : SpaceTime → ℝ)
    (τ : ℝ) : Set Control :=
  {k | MemLp k.1 ⊤ (volume.restrict M.Q) ∧ MemLp k.2 ⊤ (volume.restrict M.Q) ∧
    ∀ᵐ z ∂(volume.restrict M.Q),
      (z ∈ M.activeSet₁ c ū φb p τ → k.1 z = 0) ∧
      (z ∉ M.activeSet₁ c ū φb p τ → ū.1 z = B.lower.1 z → 0 ≤ k.1 z) ∧
      (z ∉ M.activeSet₁ c ū φb p τ → ū.1 z = B.upper.1 z → k.1 z ≤ 0) ∧
      (z ∈ activeSet₂ c ū r τ → k.2 z = 0) ∧
      (z ∉ activeSet₂ c ū r τ → ū.2 z = B.lower.2 z → 0 ≤ k.2 z) ∧
      (z ∉ activeSet₂ c ū r τ → ū.2 z = B.upper.2 z → k.2 z ≤ 0)}

/-- **Second variation of the reduced tumour cost.** For `b₂ = 0`, a control `ū` with state
`(μ̄, φ̄, σ̄)` and adjoint state `(p, q, r)`, a direction `k` and its linearized solution
`(η, ξ, θ)`,
`b₀ ‖k‖²_{L²(Q)²} + ∫_Q 2 P'(φ̄) ξ (θ - η)(p - r) - ∫_Q 2 𝕙'(φ̄) ξ k₁ p
 + ∫_Q (b₁ + P''(φ̄)(σ̄ + χ(1 - φ̄) - μ̄)(p - r) - 2 χ P'(φ̄)(p - r) - 𝕙''(φ̄) ū₁ p
 - F⁽³⁾(φ̄) q) ξ²`.
This expression is obtained from `D²J_red(ū)[k, k] = b₁ ∫_Q (φ̄ - φ̂_Q) ψ + b₁ ∫_Q ξ² + b₀ ∫_Q |k|²`
of (6.1)–(6.3), with `ψ` the bilinearized solution, by substituting (6.4) for
`b₁ ∫_Q (φ̄ - φ̂_Q) ψ`.

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, Section 6, (6.1)–(6.4). -/
noncomputable def secondVariation (c : CostData) (ū : Control) (μb φb σb p q r : SpaceTime → ℝ)
    (k : Control) (η ξ θ : SpaceTime → ℝ) : ℝ :=
  c.b₀ * M.l2NormSq k +
    (∫ z in M.Q, 2 * deriv M.P (φb z) * ξ z * (θ z - η z) * (p z - r z)) -
    (∫ z in M.Q, 2 * deriv M.h (φb z) * ξ z * k.1 z * p z) +
    ∫ z in M.Q, (c.b₁ + iteratedDeriv 2 M.P (φb z) * M.coupling (μb z) (φb z) (σb z) * (p z - r z) -
      2 * M.χ * deriv M.P (φb z) * (p z - r z) - iteratedDeriv 2 M.h (φb z) * ū.1 z * p z -
      iteratedDeriv 3 M.F (φb z) * q z) * ξ z ^ 2

/-- **Second-order coercivity condition of the tumour control problem.** For `δ, τ`:
`D²J_red(ū)[k, k] ≥ δ ‖k‖²_{L²(Q)²}` for every `k` in the `τ`-critical cone `C_τ(ū)` and every
linearized solution `(η, ξ, θ)` in the direction `k`, with `D²J_red(ū)[k, k]` given by
`Model.secondVariation`. The source's condition (6.10) asks this for some `δ, τ > 0`.

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, Section 6, (6.10). -/
def IsSecondOrderCoercive (c : CostData) (B : ControlBox) (ū : Control)
    (μb φb σb p q r : SpaceTime → ℝ) (δ τ : ℝ) : Prop :=
  ∀ k ∈ M.criticalCone c B ū φb p r τ, ∀ η ξ θ : SpaceTime → ℝ,
    M.IsLinearizedSolution ū μb φb σb k η ξ θ →
      δ * M.l2NormSq k ≤ M.secondVariation c ū μb φb σb p q r k η ξ θ

end Model

namespace Model

variable {M : Model}

private theorem clamp_aux {a b v z : ℝ} (hab : a ≤ b) (hav : a ≤ v) (hvb : v ≤ b) :
    0 ≤ (max a (min b z) - z) * (v - max a (min b z)) := by
  rcases le_total z b with hzb | hbz
  · rw [min_eq_right hzb]
    rcases le_total a z with haz | hza
    · rw [max_eq_right haz]; simp
    · rw [max_eq_left hza]; exact mul_nonneg (by linarith) (by linarith)
  · rw [min_eq_left hbz, max_eq_right hab]
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)

private theorem vi_aux {a b u d b₀ : ℝ} (hb₀ : 0 < b₀) (hab : a ≤ b) (hau : a ≤ u)
    (hub : u ≤ b) :
    (d + b₀ * u) * (max a (min b (-d / b₀)) - u) ≤ -b₀ * (max a (min b (-d / b₀)) - u) ^ 2 := by
  have key := clamp_aux (z := -d / b₀) hab hau hub
  generalize max a (min b (-d / b₀)) = P at key ⊢
  have hd : d + b₀ * u = b₀ * (u - -d / b₀) := by field_simp; ring
  rw [hd]
  generalize -d / b₀ = z at key ⊢
  nlinarith [mul_nonneg hb₀.le key]

private theorem vi_aux' {a b v d b₀ : ℝ} (hb₀ : 0 < b₀) (hab : a ≤ b) (hav : a ≤ v)
    (hvb : v ≤ b) :
    0 ≤ (d + b₀ * max a (min b (-d / b₀))) * (v - max a (min b (-d / b₀))) := by
  have key := clamp_aux (z := -d / b₀) hab hav hvb
  generalize max a (min b (-d / b₀)) = P at key ⊢
  have hd : d + b₀ * P = b₀ * (P - -d / b₀) := by field_simp; ring
  rw [hd, mul_assoc]
  exact mul_nonneg hb₀.le key

private theorem proj_aux {a b v d b₀ : ℝ} (hab : a ≤ b) (hav : a ≤ v) (hvb : v ≤ b) :
    (max a (min b (-d / b₀)) + b₀⁻¹ * d) ^ 2 ≤ (v + b₀⁻¹ * d) ^ 2 := by
  have key := clamp_aux (z := -d / b₀) hab hav hvb
  generalize max a (min b (-d / b₀)) = P at key ⊢
  have e : b₀⁻¹ * d = -(-d / b₀) := by ring
  rw [e]
  generalize -d / b₀ = z at key ⊢
  nlinarith [key, sq_nonneg (v - P)]

private theorem abs_le_of_mem {a b x : ℝ} (h1 : a ≤ x) (h2 : x ≤ b) : |x| ≤ |a| + |b| := by
  rw [abs_le]
  constructor <;> linarith [neg_abs_le a, le_abs_self b, abs_nonneg a, abs_nonneg b]

private theorem integral_sq_add {X : Type*} [MeasurableSpace X] {μ : Measure X} {a v : X → ℝ}
    (ha : MemLp a 2 μ) (hv : MemLp v 2 μ) :
    ∫ x, (a x + v x) ^ 2 ∂μ = ∫ x, a x ^ 2 ∂μ + 2 * ∫ x, a x * v x ∂μ + ∫ x, v x ^ 2 ∂μ := by
  have h1 := ha.integrable_sq
  have h2 : Integrable (fun x => a x * v x) μ := ha.integrable_mul hv
  have h3 := hv.integrable_sq
  calc ∫ x, (a x + v x) ^ 2 ∂μ = ∫ x, (a x ^ 2 + 2 * (a x * v x) + v x ^ 2) ∂μ := by
        congr 1; ext x; ring
    _ = ∫ x, (a x ^ 2 + 2 * (a x * v x)) ∂μ + ∫ x, v x ^ 2 ∂μ :=
        integral_add (h1.add (h2.const_mul 2)) h3
    _ = ∫ x, a x ^ 2 ∂μ + ∫ x, 2 * (a x * v x) ∂μ + ∫ x, v x ^ 2 ∂μ := by
        rw [integral_add h1 (h2.const_mul 2)]
    _ = _ := by rw [integral_const_mul]

/-- **The admissible controls form a convex set.** For every control box `B`, `U_ad` is convex:
if `u, v ∈ U_ad` and `a, b ≥ 0` with `a + b = 1`, then `a u + b v ∈ U_ad`.

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, Section 3 (after (C3): `U_ad` is
a nonempty, closed and convex subset of `L^∞(Q)²`). -/
theorem convex_admissibleControls (B : ControlBox) : Convex ℝ (M.admissibleControls B) := by
  intro u hu v hv a b ha hb hab
  obtain ⟨hu₁, hu₂, hu⟩ := hu
  obtain ⟨hv₁, hv₂, hv⟩ := hv
  refine ⟨(hu₁.const_smul a).add (hv₁.const_smul b), (hu₂.const_smul a).add (hv₂.const_smul b),
    ?_⟩
  filter_upwards [hu, hv] with z hz hw
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  have comb : ∀ lo hi x y : ℝ, lo ≤ x ∧ x ≤ hi → lo ≤ y ∧ y ≤ hi →
      lo ≤ a * x + b * y ∧ a * x + b * y ≤ hi := by
    intro lo hi x y hx hy
    have e1 : lo = a * lo + b * lo := by rw [← add_mul, hab, one_mul]
    have e2 : hi = a * hi + b * hi := by rw [← add_mul, hab, one_mul]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left hx.1 ha, mul_le_mul_of_nonneg_left hy.1 hb]
    · nlinarith [mul_le_mul_of_nonneg_left hx.2 ha, mul_le_mul_of_nonneg_left hy.2 hb]
  exact ⟨comb _ _ _ _ hz.1 hw.1, comb _ _ _ _ hz.2 hw.2⟩

/-- **The lower bounds are admissible.** Under (C3), the lower bound `u̲` belongs to `U_ad`; in
particular `U_ad` is nonempty.

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, Section 3 (after (C3)). -/
theorem lower_mem_admissibleControls {B : ControlBox} (hB : B.Assumptions M) :
    B.lower ∈ M.admissibleControls B :=
  ⟨hB.lower₁, hB.lower₂, hB.le.mono fun _ hz => ⟨⟨le_rfl, hz.1⟩, le_rfl, hz.2⟩⟩

/-- **The tumour cost is nonnegative.** Under (C1)–(C2) (`CostData.Assumptions`),
`J(φ, u) ≥ 0` for every `φ` and every `u`.

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, (1.1) and the proof of
Theorem 3.1 ("`J` is nonnegative"). -/
theorem cost_nonneg {c : CostData} (hc : c.Assumptions M) (φ : SpaceTime → ℝ) (u : Control) :
    0 ≤ M.cost c φ u := by
  have h1 : 0 ≤ ∫ z in M.Q, (φ z - c.targetQ z) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have h2 : 0 ≤ ∫ x in M.Ω, (φ (x, M.T) - c.targetΩ x) ^ 2 :=
    integral_nonneg fun _ => sq_nonneg _
  have h3 : 0 ≤ ∫ z in M.Q, (u.1 z ^ 2 + u.2 z ^ 2) := integral_nonneg fun _ => by positivity
  have hb₀ := hc.b₀_pos
  have hb₁ := hc.b₁_nonneg
  have hb₂ := hc.b₂_nonneg
  have a1 : 0 ≤ c.b₁ / 2 * ∫ z in M.Q, (φ z - c.targetQ z) ^ 2 := mul_nonneg (by linarith) h1
  have a2 : 0 ≤ c.b₂ / 2 * ∫ x in M.Ω, (φ (x, M.T) - c.targetΩ x) ^ 2 :=
    mul_nonneg (by linarith) h2
  have a3 : 0 ≤ c.b₀ / 2 * ∫ z in M.Q, (u.1 z ^ 2 + u.2 z ^ 2) := mul_nonneg (by linarith) h3
  simp only [cost]
  linarith

/-- **Exact second-order expansion of the tumour cost.** If `φ - φ̂_Q`, `v`, `u₁`, `u₂`, `k₁`, `k₂`
belong to `L²(Q)` and the final-time slices `φ(·, T) - φ̂_Ω` and `v(·, T)` belong to `L²(Ω)`, then
`J(φ + v, u + k) = J(φ, u) + DJ(φ, u)[v, k] + D²J[(v, k), (v, k)] / 2`, where
`DJ(φ, u)[v, k] = b₁ ∫_Q (φ - φ̂_Q) v + b₂ ∫_Ω (φ(·, T) - φ̂_Ω) v(·, T) + b₀ ∫_Q u · k` and
`D²J[(v, k), (v, k)] = b₁ ∫_Q v² + b₂ ∫_Ω v(·, T)² + b₀ ∫_Q |k|²`, with no remainder; for
`b₂ = 0` the second-order term is (6.1).

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, (1.1), (6.1) and (6.3). -/
theorem cost_add (c : CostData) {φ v : SpaceTime → ℝ} {u k : Control}
    (hφ : MemLp (fun z => φ z - c.targetQ z) 2 (volume.restrict M.Q))
    (hv : MemLp v 2 (volume.restrict M.Q))
    (hφT : MemLp (fun x => φ (x, M.T) - c.targetΩ x) 2 (volume.restrict M.Ω))
    (hvT : MemLp (fun x => v (x, M.T)) 2 (volume.restrict M.Ω))
    (hu₁ : MemLp u.1 2 (volume.restrict M.Q)) (hu₂ : MemLp u.2 2 (volume.restrict M.Q))
    (hk₁ : MemLp k.1 2 (volume.restrict M.Q)) (hk₂ : MemLp k.2 2 (volume.restrict M.Q)) :
    M.cost c (φ + v) (u + k) = M.cost c φ u +
      (c.b₁ * (∫ z in M.Q, (φ z - c.targetQ z) * v z) +
        c.b₂ * (∫ x in M.Ω, (φ (x, M.T) - c.targetΩ x) * v (x, M.T)) +
        c.b₀ * ∫ z in M.Q, (u.1 z * k.1 z + u.2 z * k.2 z)) +
      (c.b₁ * (∫ z in M.Q, v z ^ 2) + c.b₂ * (∫ x in M.Ω, v (x, M.T) ^ 2) +
        c.b₀ * ∫ z in M.Q, (k.1 z ^ 2 + k.2 z ^ 2)) / 2 := by
  have e1 : ∫ z in M.Q, ((φ + v) z - c.targetQ z) ^ 2 =
      (∫ z in M.Q, (φ z - c.targetQ z) ^ 2) + 2 * (∫ z in M.Q, (φ z - c.targetQ z) * v z) +
        ∫ z in M.Q, v z ^ 2 := by
    calc ∫ z in M.Q, ((φ + v) z - c.targetQ z) ^ 2
        = ∫ z in M.Q, ((φ z - c.targetQ z) + v z) ^ 2 := by
          congr 1; ext z; simp only [Pi.add_apply]; ring
      _ = _ := integral_sq_add hφ hv
  have e2 : ∫ x in M.Ω, ((φ + v) (x, M.T) - c.targetΩ x) ^ 2 =
      (∫ x in M.Ω, (φ (x, M.T) - c.targetΩ x) ^ 2) +
        2 * (∫ x in M.Ω, (φ (x, M.T) - c.targetΩ x) * v (x, M.T)) +
        ∫ x in M.Ω, v (x, M.T) ^ 2 := by
    calc ∫ x in M.Ω, ((φ + v) (x, M.T) - c.targetΩ x) ^ 2
        = ∫ x in M.Ω, ((φ (x, M.T) - c.targetΩ x) + v (x, M.T)) ^ 2 := by
          congr 1; ext x; simp only [Pi.add_apply]; ring
      _ = _ := integral_sq_add hφT hvT
  have i11 : Integrable (fun z => (u.1 z + k.1 z) ^ 2) (volume.restrict M.Q) :=
    (hu₁.add hk₁).integrable_sq
  have i12 : Integrable (fun z => (u.2 z + k.2 z) ^ 2) (volume.restrict M.Q) :=
    (hu₂.add hk₂).integrable_sq
  have e3 : ∫ z in M.Q, ((u + k).1 z ^ 2 + (u + k).2 z ^ 2) =
      (∫ z in M.Q, (u.1 z ^ 2 + u.2 z ^ 2)) + 2 * (∫ z in M.Q, (u.1 z * k.1 z + u.2 z * k.2 z)) +
        ∫ z in M.Q, (k.1 z ^ 2 + k.2 z ^ 2) := by
    have s1 : ∫ z in M.Q, ((u + k).1 z ^ 2 + (u + k).2 z ^ 2) =
        (∫ z in M.Q, (u.1 z + k.1 z) ^ 2) + ∫ z in M.Q, (u.2 z + k.2 z) ^ 2 := by
      rw [← integral_add i11 i12]
      rfl
    have s2 : ∫ z in M.Q, (u.1 z ^ 2 + u.2 z ^ 2) =
        (∫ z in M.Q, u.1 z ^ 2) + ∫ z in M.Q, u.2 z ^ 2 :=
      integral_add hu₁.integrable_sq hu₂.integrable_sq
    have s3 : ∫ z in M.Q, (u.1 z * k.1 z + u.2 z * k.2 z) =
        (∫ z in M.Q, u.1 z * k.1 z) + ∫ z in M.Q, u.2 z * k.2 z :=
      integral_add (hu₁.integrable_mul hk₁) (hu₂.integrable_mul hk₂)
    have s4 : ∫ z in M.Q, (k.1 z ^ 2 + k.2 z ^ 2) =
        (∫ z in M.Q, k.1 z ^ 2) + ∫ z in M.Q, k.2 z ^ 2 :=
      integral_add hk₁.integrable_sq hk₂.integrable_sq
    rw [s1, s2, s3, s4, integral_sq_add hu₁ hk₁, integral_sq_add hu₂ hk₂]
    ring
  unfold cost
  rw [e1, e2, e3]
  ring

/-- **The zero direction is critical.** `0 ∈ C_τ(ū)` for every `τ`.

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, Section 6, (6.7)–(6.9). -/
theorem zero_mem_criticalCone (c : CostData) (B : ControlBox) (ū : Control)
    (φb p r : SpaceTime → ℝ) (τ : ℝ) : (0 : Control) ∈ M.criticalCone c B ū φb p r τ :=
  ⟨MemLp.zero, MemLp.zero, ae_of_all _ fun _ => by simp⟩

/-- **The critical cone is closed under addition.** If `k, k' ∈ C_τ(ū)` then `k + k' ∈ C_τ(ū)`.

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, Section 6, (6.7)–(6.9). -/
theorem add_mem_criticalCone {c : CostData} {B : ControlBox} {ū : Control}
    {φb p r : SpaceTime → ℝ} {τ : ℝ} {k k' : Control}
    (hk : k ∈ M.criticalCone c B ū φb p r τ) (hk' : k' ∈ M.criticalCone c B ū φb p r τ) :
    k + k' ∈ M.criticalCone c B ū φb p r τ := by
  obtain ⟨h1, h2, h⟩ := hk
  obtain ⟨h1', h2', h'⟩ := hk'
  refine ⟨h1.add h1', h2.add h2', ?_⟩
  filter_upwards [h, h'] with z hz hz'
  simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hz
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hz'
  exact ⟨fun hA => by rw [a1 hA, b1 hA, add_zero], fun hA hl => add_nonneg (a2 hA hl) (b2 hA hl),
    fun hA hu => add_nonpos (a3 hA hu) (b3 hA hu), fun hA => by rw [a4 hA, b4 hA, add_zero],
    fun hA hl => add_nonneg (a5 hA hl) (b5 hA hl), fun hA hu => add_nonpos (a6 hA hu) (b6 hA hu)⟩

/-- **The critical cone is closed under nonnegative scaling.** If `k ∈ C_τ(ū)` and `a ≥ 0`, then
`a k ∈ C_τ(ū)`; with `add_mem_criticalCone`, `C_τ(ū)` is a convex cone.

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, Section 6, (6.7)–(6.9). -/
theorem smul_mem_criticalCone {c : CostData} {B : ControlBox} {ū : Control}
    {φb p r : SpaceTime → ℝ} {τ a : ℝ} (ha : 0 ≤ a) {k : Control}
    (hk : k ∈ M.criticalCone c B ū φb p r τ) : a • k ∈ M.criticalCone c B ū φb p r τ := by
  obtain ⟨h1, h2, h⟩ := hk
  refine ⟨h1.const_smul a, h2.const_smul a, ?_⟩
  filter_upwards [h] with z hz
  simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hz
  exact ⟨fun hA => by rw [a1 hA, mul_zero], fun hA hl => mul_nonneg ha (a2 hA hl),
    fun hA hu => mul_nonpos_of_nonneg_of_nonpos ha (a3 hA hu), fun hA => by rw [a4 hA, mul_zero],
    fun hA hl => mul_nonneg ha (a5 hA hl),
    fun hA hu => mul_nonpos_of_nonneg_of_nonpos ha (a6 hA hu)⟩

/-- **The critical cone grows with the threshold.** If `τ ≤ τ'` then `C_τ(ū) ⊆ C_τ'(ū)`: the
strongly active sets shrink as `τ` grows, so fewer directions are forced to vanish.

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, Section 6, (6.7)–(6.9). -/
theorem criticalCone_mono {c : CostData} {B : ControlBox} {ū : Control}
    {φb p r : SpaceTime → ℝ} {τ τ' : ℝ} (hττ' : τ ≤ τ') :
    M.criticalCone c B ū φb p r τ ⊆ M.criticalCone c B ū φb p r τ' := by
  rintro k ⟨h1, h2, h⟩
  refine ⟨h1, h2, h.mono fun z hz => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hz
  have s1 : z ∈ M.activeSet₁ c ū φb p τ' → z ∈ M.activeSet₁ c ū φb p τ :=
    fun hz => lt_of_le_of_lt hττ' hz
  have s2 : z ∈ activeSet₂ c ū r τ' → z ∈ activeSet₂ c ū r τ := fun hz => lt_of_le_of_lt hττ' hz
  refine ⟨fun hA => a1 (s1 hA), fun _ hl => ?_, fun _ hu => ?_, fun hA => a4 (s2 hA),
    fun _ hl => ?_, fun _ hu => ?_⟩
  · by_cases hA : z ∈ M.activeSet₁ c ū φb p τ
    · simp [a1 hA]
    · exact a2 hA hl
  · by_cases hA : z ∈ M.activeSet₁ c ū φb p τ
    · simp [a1 hA]
    · exact a3 hA hu
  · by_cases hA : z ∈ activeSet₂ c ū r τ
    · simp [a4 hA]
    · exact a5 hA hl
  · by_cases hA : z ∈ activeSet₂ c ū r τ
    · simp [a4 hA]
    · exact a6 hA hu

/-- **Admissible increments are critical off the strongly active sets.** If `u, ū ∈ U_ad` and
`u = ū` almost everywhere on `A¹_τ` (first component) and on `A²_τ` (second component), then
`u - ū ∈ C_τ(ū)`: the sign conditions at the bounds hold automatically.

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, Section 6, (6.7)–(6.9) and (C3). -/
theorem sub_mem_criticalCone {c : CostData} {B : ControlBox} {ū u : Control}
    {φb p r : SpaceTime → ℝ} {τ : ℝ} (hu : u ∈ M.admissibleControls B)
    (hū : ū ∈ M.admissibleControls B)
    (hA : ∀ᵐ z ∂(volume.restrict M.Q), (z ∈ M.activeSet₁ c ū φb p τ → u.1 z = ū.1 z) ∧
      (z ∈ activeSet₂ c ū r τ → u.2 z = ū.2 z)) :
    u - ū ∈ M.criticalCone c B ū φb p r τ := by
  obtain ⟨hu₁, hu₂, hu⟩ := hu
  obtain ⟨hū₁, hū₂, -⟩ := hū
  refine ⟨hu₁.sub hū₁, hu₂.sub hū₂, ?_⟩
  filter_upwards [hu, hA] with z hz hAz
  simp only [Prod.fst_sub, Prod.snd_sub, Pi.sub_apply]
  exact ⟨fun h => by rw [hAz.1 h, sub_self], fun _ hl => by rw [hl]; linarith [hz.1.1],
    fun _ hh => by rw [hh]; linarith [hz.1.2], fun h => by rw [hAz.2 h, sub_self],
    fun _ hl => by rw [hl]; linarith [hz.2.1], fun _ hh => by rw [hh]; linarith [hz.2.2]⟩

/-- **Coercivity on a critical cone passes to smaller thresholds.** If the second-order
coercivity condition holds with constants `δ, τ` and `τ' ≤ τ`, it holds with `δ, τ'`, since
`C_τ'(ū) ⊆ C_τ(ū)`.

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, Section 6, (6.7)–(6.10). -/
theorem IsSecondOrderCoercive.mono {c : CostData} {B : ControlBox} {ū : Control}
    {μb φb σb p q r : SpaceTime → ℝ} {δ τ τ' : ℝ}
    (h : M.IsSecondOrderCoercive c B ū μb φb σb p q r δ τ) (hτ : τ' ≤ τ) :
    M.IsSecondOrderCoercive c B ū μb φb σb p q r δ τ' :=
  fun k hk => h k (criticalCone_mono hτ hk)

/-- **The second variation is quadratic in the direction.** Scaling the direction `k` and its
linearized solution `(η, ξ, θ)` by `a` scales the second variation by `a²`.

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, Section 6, (6.1)–(6.4). -/
theorem secondVariation_smul (c : CostData) (ū : Control) (μb φb σb p q r : SpaceTime → ℝ)
    (a : ℝ) (k : Control) (η ξ θ : SpaceTime → ℝ) :
    M.secondVariation c ū μb φb σb p q r (a • k) (a • η) (a • ξ) (a • θ) =
      a ^ 2 * M.secondVariation c ū μb φb σb p q r k η ξ θ := by
  unfold secondVariation l2NormSq
  simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
  have e1 : ∫ z in M.Q, ((a * k.1 z) ^ 2 + (a * k.2 z) ^ 2) =
      a ^ 2 * ∫ z in M.Q, (k.1 z ^ 2 + k.2 z ^ 2) := by
    rw [← integral_const_mul]; congr 1; ext z; ring
  have e2 : ∫ z in M.Q, 2 * deriv M.P (φb z) * (a * ξ z) * (a * θ z - a * η z) * (p z - r z) =
      a ^ 2 * ∫ z in M.Q, 2 * deriv M.P (φb z) * ξ z * (θ z - η z) * (p z - r z) := by
    rw [← integral_const_mul]; congr 1; ext z; ring
  have e3 : ∫ z in M.Q, 2 * deriv M.h (φb z) * (a * ξ z) * (a * k.1 z) * p z =
      a ^ 2 * ∫ z in M.Q, 2 * deriv M.h (φb z) * ξ z * k.1 z * p z := by
    rw [← integral_const_mul]; congr 1; ext z; ring
  have e4 : ∫ z in M.Q, (c.b₁ + iteratedDeriv 2 M.P (φb z) * M.coupling (μb z) (φb z) (σb z) *
        (p z - r z) - 2 * M.χ * deriv M.P (φb z) * (p z - r z) -
        iteratedDeriv 2 M.h (φb z) * ū.1 z * p z - iteratedDeriv 3 M.F (φb z) * q z) *
        (a * ξ z) ^ 2 =
      a ^ 2 * ∫ z in M.Q, (c.b₁ + iteratedDeriv 2 M.P (φb z) * M.coupling (μb z) (φb z) (σb z) *
        (p z - r z) - 2 * M.χ * deriv M.P (φb z) * (p z - r z) -
        iteratedDeriv 2 M.h (φb z) * ū.1 z * p z - iteratedDeriv 3 M.F (φb z) * q z) *
        ξ z ^ 2 := by
    rw [← integral_const_mul]; congr 1; ext z; ring
  rw [e1, e2, e3, e4]
  ring

/-- **Box variational inequalities are pointwise projections.** Let `Ω` be bounded, `B` satisfy
(C3), `b₀ > 0`, `d = (d₁, d₂) ∈ L²(Q)²` and `ū ∈ U_ad`. Then
`∫_Q (d + b₀ ū) · (u - ū) ≥ 0` for all `u ∈ U_ad` if and only if, almost everywhere in `Q`,
`ūᵢ = max(u̲ᵢ, min(ûᵢ, -dᵢ / b₀))` for `i = 1, 2`.

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, Theorem 5.4 (`ū` is the
`L²(Q)²`-orthogonal projection of `-b₀⁻¹ d` onto `U_ad`). -/
theorem satisfiesVariationalInequality_iff (hΩ : Bornology.IsBounded M.Ω) {B : ControlBox}
    (hB : B.Assumptions M) {b₀ : ℝ} (hb₀ : 0 < b₀) {d ū : Control}
    (hd₁ : MemLp d.1 2 (volume.restrict M.Q)) (hd₂ : MemLp d.2 2 (volume.restrict M.Q))
    (hū : ū ∈ M.admissibleControls B) :
    M.SatisfiesVariationalInequality b₀ B d ū ↔
      (ū.1 =ᵐ[volume.restrict M.Q] fun z => max (B.lower.1 z) (min (B.upper.1 z) (-d.1 z / b₀)))
        ∧ (ū.2 =ᵐ[volume.restrict M.Q]
          fun z => max (B.lower.2 z) (min (B.upper.2 z) (-d.2 z / b₀))) := by
  have : IsFiniteMeasure (volume.restrict M.Q) :=
    isFiniteMeasure_restrict.2 (volume_cylinder_lt_top hΩ M.T).ne
  obtain ⟨hū₁, hū₂, hūbox⟩ := hū
  constructor
  · intro hVI
    set P₁ : SpaceTime → ℝ := fun z => max (B.lower.1 z) (min (B.upper.1 z) (-d.1 z / b₀))
      with hP₁def
    set P₂ : SpaceTime → ℝ := fun z => max (B.lower.2 z) (min (B.upper.2 z) (-d.2 z / b₀))
      with hP₂def
    have mP₁ : MemLp P₁ ⊤ (volume.restrict M.Q) := by
      refine MemLp.of_le (hB.lower₁.norm.add hB.upper₁.norm) ?_ ?_
      · exact (hB.lower₁.aestronglyMeasurable.aemeasurable.max
          (hB.upper₁.aestronglyMeasurable.aemeasurable.min
            (hd₁.aestronglyMeasurable.aemeasurable.neg.div_const b₀))).aestronglyMeasurable
      · filter_upwards [hB.le] with z hz
        simp only [Pi.add_apply, Real.norm_eq_abs]
        rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ |B.lower.1 z| + |B.upper.1 z|)]
        exact abs_le_of_mem (le_max_left _ _) (max_le hz.1 (min_le_left _ _))
    have mP₂ : MemLp P₂ ⊤ (volume.restrict M.Q) := by
      refine MemLp.of_le (hB.lower₂.norm.add hB.upper₂.norm) ?_ ?_
      · exact (hB.lower₂.aestronglyMeasurable.aemeasurable.max
          (hB.upper₂.aestronglyMeasurable.aemeasurable.min
            (hd₂.aestronglyMeasurable.aemeasurable.neg.div_const b₀))).aestronglyMeasurable
      · filter_upwards [hB.le] with z hz
        simp only [Pi.add_apply, Real.norm_eq_abs]
        rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ |B.lower.2 z| + |B.upper.2 z|)]
        exact abs_le_of_mem (le_max_left _ _) (max_le hz.2 (min_le_left _ _))
    have hPmem : ((P₁, P₂) : Control) ∈ M.admissibleControls B := by
      refine ⟨mP₁, mP₂, ?_⟩
      filter_upwards [hB.le] with z hz
      exact ⟨⟨le_max_left _ _, max_le hz.1 (min_le_left _ _)⟩,
        ⟨le_max_left _ _, max_le hz.2 (min_le_left _ _)⟩⟩
    have h := hVI _ hPmem
    have n₁ := hū₁.mono_exponent (p := 2) le_top
    have n₂ := hū₂.mono_exponent (p := 2) le_top
    have m₁ := mP₁.mono_exponent (p := 2) le_top
    have m₂ := mP₂.mono_exponent (p := 2) le_top
    have hf : Integrable (fun z => (d.1 z + b₀ * ū.1 z) * (P₁ z - ū.1 z) +
        (d.2 z + b₀ * ū.2 z) * (P₂ z - ū.2 z)) (volume.restrict M.Q) :=
      ((hd₁.add (n₁.const_mul b₀)).integrable_mul (m₁.sub n₁)).add
        ((hd₂.add (n₂.const_mul b₀)).integrable_mul (m₂.sub n₂))
    have hS : Integrable (fun z => (P₁ z - ū.1 z) ^ 2 + (P₂ z - ū.2 z) ^ 2)
        (volume.restrict M.Q) :=
      (m₁.sub n₁).integrable_sq.add (m₂.sub n₂).integrable_sq
    have hle : ∫ z in M.Q, ((d.1 z + b₀ * ū.1 z) * (P₁ z - ū.1 z) +
        (d.2 z + b₀ * ū.2 z) * (P₂ z - ū.2 z)) ≤
        ∫ z in M.Q, -b₀ * ((P₁ z - ū.1 z) ^ 2 + (P₂ z - ū.2 z) ^ 2) := by
      refine integral_mono_ae hf (hS.const_mul (-b₀)) ?_
      filter_upwards [hūbox, hB.le] with z hz hBz
      have a1 := vi_aux (d := d.1 z) hb₀ hBz.1 hz.1.1 hz.1.2
      have a2 := vi_aux (d := d.2 z) hb₀ hBz.2 hz.2.1 hz.2.2
      simp only [hP₁def, hP₂def]
      linarith
    rw [integral_const_mul] at hle
    have hS0 : 0 ≤ ∫ z in M.Q, ((P₁ z - ū.1 z) ^ 2 + (P₂ z - ū.2 z) ^ 2) :=
      integral_nonneg fun _ => by positivity
    have hint : ∫ z in M.Q, ((P₁ z - ū.1 z) ^ 2 + (P₂ z - ū.2 z) ^ 2) = 0 := by
      nlinarith
    rw [integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ => by positivity) hS] at hint
    constructor
    · filter_upwards [hint] with z hz
      simp only [Pi.zero_apply] at hz
      nlinarith [sq_nonneg (P₁ z - ū.1 z), sq_nonneg (P₂ z - ū.2 z)]
    · filter_upwards [hint] with z hz
      simp only [Pi.zero_apply] at hz
      nlinarith [sq_nonneg (P₁ z - ū.1 z), sq_nonneg (P₂ z - ū.2 z)]
  · rintro ⟨h1, h2⟩ u hu
    refine integral_nonneg_of_ae ?_
    filter_upwards [h1, h2, hu.2.2, hB.le] with z hz1 hz2 hu hBz
    simp only [Pi.zero_apply]
    rw [hz1, hz2]
    exact add_nonneg (vi_aux' hb₀ hBz.1 hu.1.1 hu.1.2) (vi_aux' hb₀ hBz.2 hu.2.1 hu.2.2)

/-- **Box variational inequalities give the `L²` projection.** Let `Ω` be bounded, `B` satisfy
(C3), `b₀ > 0`, `d = (d₁, d₂) ∈ L²(Q)²` and `ū ∈ U_ad`, and let `ū` satisfy the variational
inequality `∫_Q (d + b₀ ū) · (u - ū) ≥ 0` for all `u ∈ U_ad`. Then for every `u ∈ U_ad`,
`∫_Q ((ū₁ + b₀⁻¹ d₁)² + (ū₂ + b₀⁻¹ d₂)²) ≤ ∫_Q ((u₁ + b₀⁻¹ d₁)² + (u₂ + b₀⁻¹ d₂)²)`:
`ū` is the `L²(Q)²`-orthogonal projection of `-b₀⁻¹ d` onto `U_ad`.

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, Theorem 5.4 (last statement). -/
theorem integral_sq_le_of_satisfiesVariationalInequality (hΩ : Bornology.IsBounded M.Ω)
    {B : ControlBox} (hB : B.Assumptions M) {b₀ : ℝ} (hb₀ : 0 < b₀) {d ū : Control}
    (hd₁ : MemLp d.1 2 (volume.restrict M.Q)) (hd₂ : MemLp d.2 2 (volume.restrict M.Q))
    (hū : ū ∈ M.admissibleControls B) (hVI : M.SatisfiesVariationalInequality b₀ B d ū)
    {u : Control} (hu : u ∈ M.admissibleControls B) :
    ∫ z in M.Q, ((ū.1 z + b₀⁻¹ * d.1 z) ^ 2 + (ū.2 z + b₀⁻¹ * d.2 z) ^ 2) ≤
      ∫ z in M.Q, ((u.1 z + b₀⁻¹ * d.1 z) ^ 2 + (u.2 z + b₀⁻¹ * d.2 z) ^ 2) := by
  have : IsFiniteMeasure (volume.restrict M.Q) :=
    isFiniteMeasure_restrict.2 (volume_cylinder_lt_top hΩ M.T).ne
  obtain ⟨h1, h2⟩ := (satisfiesVariationalInequality_iff hΩ hB hb₀ hd₁ hd₂ hū).1 hVI
  have g₁ := hd₁.const_mul b₀⁻¹
  have g₂ := hd₂.const_mul b₀⁻¹
  refine integral_mono_ae
    (((hū.1.mono_exponent (p := 2) le_top).add g₁).integrable_sq.add
      ((hū.2.1.mono_exponent (p := 2) le_top).add g₂).integrable_sq)
    (((hu.1.mono_exponent (p := 2) le_top).add g₁).integrable_sq.add
      ((hu.2.1.mono_exponent (p := 2) le_top).add g₂).integrable_sq) ?_
  filter_upwards [h1, h2, hu.2.2, hB.le] with z hz1 hz2 hu hBz
  rw [hz1, hz2]
  exact add_le_add (proj_aux hBz.1 hu.1.1 hu.1.2) (proj_aux hBz.2 hu.2.1 hu.2.2)

/-- **First-order condition as a projection formula.** Let `Ω` be bounded, (C1)–(C3) hold,
`ū ∈ U_ad`, and `𝕙(φ̄) p, r ∈ L²(Q)`. Then `ū` satisfies (5.9) with `d = (-𝕙(φ̄) p, r)` if and only
if, almost everywhere in `Q`,
`ū₁ = max(u̲₁, min(û₁, 𝕙(φ̄) p / b₀))` and `ū₂ = max(u̲₂, min(û₂, -r / b₀))`.

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, Theorem 5.4. -/
theorem satisfiesFirstOrderCondition_iff (hΩ : Bornology.IsBounded M.Ω) {c : CostData}
    (hc : c.Assumptions M) {B : ControlBox} (hB : B.Assumptions M) {ū : Control}
    {φb p r : SpaceTime → ℝ}
    (hd₁ : MemLp (fun z => -M.h (φb z) * p z) 2 (volume.restrict M.Q))
    (hr : MemLp r 2 (volume.restrict M.Q)) (hū : ū ∈ M.admissibleControls B) :
    M.SatisfiesFirstOrderCondition c B ū φb p r ↔
      (ū.1 =ᵐ[volume.restrict M.Q]
        fun z => max (B.lower.1 z) (min (B.upper.1 z) (M.h (φb z) * p z / c.b₀))) ∧
      (ū.2 =ᵐ[volume.restrict M.Q]
        fun z => max (B.lower.2 z) (min (B.upper.2 z) (-r z / c.b₀))) := by
  have key := satisfiesVariationalInequality_iff (d := M.firstOrderDirection φb p r) hΩ hB
    hc.b₀_pos hd₁ hr hū
  simpa only [SatisfiesFirstOrderCondition, firstOrderDirection, neg_mul, neg_neg] using key

end Model

end Domains.Biology.CancerGenomics.ChemotacticTumourControl
