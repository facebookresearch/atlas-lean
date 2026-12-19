/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Topology.MetricSpace.Holder
public import MathlibExt.Analysis.PDE.CylinderSobolev

/-!
# Optimal space–time treatment in the reaction–diffusion SICA model

Zine, El Adraoui and Torres's spatiotemporal SICA model of HIV/AIDS transmission. On a bounded
domain `Ω ⊂ ℝ²` with boundary of class `C^{2+α}` and `Q = (0, T) × Ω`, the densities of
susceptible (`S`), HIV-infected without AIDS symptoms (`I`), chronic HIV under treatment (`C`) and
AIDS (`A`) individuals satisfy, with homogeneous Neumann boundary conditions,

  `∂ₜS = d_S ΔS + Λ - β (I + η_C C + η_A A) S - μ S + u I`,
  `∂ₜI = d_I ΔI + β (I + η_C C + η_A A) S - ξ₃ I + γ A + ω C - u I`,
  `∂ₜC = d_C ΔC + φ I - ξ₂ C`,
  `∂ₜA = d_A ΔA + ρ I - ξ₁ A`,

where the treatment intensity `u ∈ U_ad = {u ∈ L²(Q) | 0 ≤ u ≤ 1 a.e.}` moves infected individuals
back to the susceptible class. With weights `a, b > 0`, the treatment program minimizes
`J(z, u) = ∫_Q a I + (b / 2) ‖u‖²_{L²(Q)}` for `z = (S, I, C, A)`.

This module defines

* `IsC2AlphaDomain`: bounded domains of `ℝ²` with boundary of class `C^{2,α}`;
* `Params`, `Params.Hypotheses`, the diffusion coefficients `Params.diffusion`, the force of
  infection `Params.force`, the reaction terms `Params.reaction`, their Jacobian
  `Params.jacobian` in the state and their derivative `controlDeriv` in the control;
* `IsStrongSolution`, strong solutions of a diagonal reaction–diffusion system with homogeneous
  Neumann conditions and a prescribed value at one time, and its instances `IsState` (the SICA
  system), `IsLinearizedState` (the linearized system) and `IsAdjointState` (the adjoint system);
* `admissibleControls`, `cost`, `IsOptimalPair` and `w12Norm`, the norm of
  `W^{1,2}(0, T; L²(Ω))`;

and proves the facts that need no parabolic theory: the exact second-order expansion of the
reaction terms (`reaction_add`, `reaction_add_control`), which identifies `Params.jacobian` and
`controlDeriv` as their derivatives; the convexity of `U_ad`; the projection form of the pointwise
variational inequality over `[0, 1]` (`variationalInequality_iff`); that the unit disc is a
`C^{2,α}` domain; and that the zero function is a strong solution of the homogeneous problems.

## Conventions

* Space is `ℝ² = EuclideanSpace ℝ (Fin 2)`. Functions on `Q` are curried with time first,
  `f t x = f(t, x)`, and the cylinder `(0, T) × Ω` is
  `MathlibExt.Analysis.PDE.CylinderSobolev.cylinder`, with Lebesgue measure.
* A state is a family `z : Fin 4 → ℝ → ℝ² → ℝ` with `z 0 = S`, `z 1 = I`, `z 2 = C` and
  `z 3 = A`; points of the state space are vectors `Fin 4 → ℝ` in the same order. The source
  numbers the components from `1` to `4`.
* Sobolev classes, weak time derivatives, weak Laplacians and the weak homogeneous Neumann
  condition are those of `MathlibExt.Analysis.PDE.CylinderSobolev`.

## References

* H. Zine, A. El Adraoui, D. F. M. Torres, "Mathematical analysis, forecasting and optimal
  control of HIV/AIDS spatiotemporal transmission with a reaction diffusion SICA model", AIMS
  Mathematics 7 (2022), 16519–16535, <https://doi.org/10.3934/math.2022904>. Numbering follows
  the arXiv version, <https://doi.org/10.48550/arXiv.2207.02527>: system (3.2) of Section 3, the
  operator `A`, its domain `D(A)` and the set `U_ad` (4.2) of Section 4, Theorem 1, the cost (5.1)
  and Theorem 2 of Section 5, and Theorem 3, the adjoint system (6.1), Lemma 4 and Theorem 5 of
  Section 6.
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.ReactionDiffusionSICA

open MeasureTheory Set Function Matrix
open scoped ENNReal NNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.CylinderSobolev

/-! ### The domain -/

/-- **Bounded domain with `C^{2,α}` boundary.** `Ω ⊆ ℝ²` is connected (in particular nonempty) and
bounded, and `Ω = {x | ρ x < 0}` for a `C²` function `ρ : ℝ² → ℝ` whose second derivative `D²ρ` is
Hölder continuous with exponent `α` and whose derivative `Dρ(x)` does not vanish at any `x` with
`ρ x = 0`.

Source: H. Zine, A. El Adraoui, D. F. M. Torres, AIMS Mathematics 7 (2022), arXiv:2207.02527,
Theorem 1 ("a bounded domain from `ℝ²` with a boundary of class `C^{2+α}`, `α > 0`"). -/
def IsC2AlphaDomain (α : ℝ≥0) (Ω : Set (E 2)) : Prop :=
  IsConnected Ω ∧ Bornology.IsBounded Ω ∧
    ∃ ρ : E 2 → ℝ, ContDiff ℝ 2 ρ ∧ (∃ C : ℝ≥0, HolderWith C α (fderiv ℝ (fderiv ℝ ρ))) ∧
      Ω = {x | ρ x < 0} ∧ ∀ x, ρ x = 0 → fderiv ℝ ρ x ≠ 0

/-! ### Parameters and reaction terms -/

/-- **Parameters of the reaction–diffusion SICA model.** The diffusion coefficients `d_S`, `d_I`,
`d_C`, `d_A` of the four classes, the recruitment rate `Λ`, the transmission rate `β`, the
modification parameters `η_C`, `η_A` of the infectiousness of chronic and AIDS individuals, the
natural death rate `μ`, the total exit rates `ξ₁`, `ξ₂`, `ξ₃` of the `A`, `C` and `I` classes,
the treatment rate `φ` of `I` individuals, the default treatment rate `ρ` of `I` individuals, the
AIDS treatment rate `γ` and the default treatment rate `ω` of `C` individuals. Their conditions
are `Params.Hypotheses`.

Source: H. Zine, A. El Adraoui, D. F. M. Torres, AIMS Mathematics 7 (2022), arXiv:2207.02527,
Section 3, system (3.2) and Table 1. -/
structure Params where
  /-- The diffusion coefficient `d_S` of susceptible individuals. -/
  dS : ℝ
  /-- The diffusion coefficient `d_I` of HIV-infected individuals without AIDS symptoms. -/
  dI : ℝ
  /-- The diffusion coefficient `d_C` of chronic individuals under treatment. -/
  dC : ℝ
  /-- The diffusion coefficient `d_A` of individuals with AIDS. -/
  dA : ℝ
  /-- The recruitment rate `Λ`. -/
  Λ : ℝ
  /-- The HIV transmission rate `β`. -/
  β : ℝ
  /-- The modification parameter `η_C` of the infectiousness of chronic individuals. -/
  ηC : ℝ
  /-- The modification parameter `η_A` of the infectiousness of AIDS individuals. -/
  ηA : ℝ
  /-- The natural death rate `μ`. -/
  μ : ℝ
  /-- The total exit rate `ξ₁` of the `A` class. -/
  ξ₁ : ℝ
  /-- The total exit rate `ξ₂` of the `C` class. -/
  ξ₂ : ℝ
  /-- The total exit rate `ξ₃` of the `I` class. -/
  ξ₃ : ℝ
  /-- The HIV treatment rate `φ` of `I` individuals. -/
  φ : ℝ
  /-- The default treatment rate `ρ` of `I` individuals. -/
  ρ : ℝ
  /-- The AIDS treatment rate `γ`. -/
  γ : ℝ
  /-- The default treatment rate `ω` of `C` individuals. -/
  ω : ℝ

namespace Params

variable (P : Params)

/-- **Hypotheses on the SICA parameters.** The diffusion coefficients `d_S`, `d_I`, `d_C`, `d_A`
are positive, and the rates `Λ`, `β`, `η_C`, `η_A`, `μ`, `ξ₁`, `ξ₂`, `ξ₃`, `φ`, `ρ`, `γ`, `ω`
are nonnegative. The source's Theorem 1 takes all parameters nonnegative and does not ask the
diffusion coefficients to be positive; their positivity is assumed here.

Source: H. Zine, A. El Adraoui, D. F. M. Torres, AIMS Mathematics 7 (2022), arXiv:2207.02527,
Section 4, the diffusion operator `A`, and Theorem 1 ("nonnegative parameters"). -/
structure Hypotheses : Prop where
  /-- `d_S > 0`. -/
  dS_pos : 0 < P.dS
  /-- `d_I > 0`. -/
  dI_pos : 0 < P.dI
  /-- `d_C > 0`. -/
  dC_pos : 0 < P.dC
  /-- `d_A > 0`. -/
  dA_pos : 0 < P.dA
  /-- `Λ ≥ 0`. -/
  Λ_nonneg : 0 ≤ P.Λ
  /-- `β ≥ 0`. -/
  β_nonneg : 0 ≤ P.β
  /-- `η_C ≥ 0`. -/
  ηC_nonneg : 0 ≤ P.ηC
  /-- `η_A ≥ 0`. -/
  ηA_nonneg : 0 ≤ P.ηA
  /-- `μ ≥ 0`. -/
  μ_nonneg : 0 ≤ P.μ
  /-- `ξ₁ ≥ 0`. -/
  ξ₁_nonneg : 0 ≤ P.ξ₁
  /-- `ξ₂ ≥ 0`. -/
  ξ₂_nonneg : 0 ≤ P.ξ₂
  /-- `ξ₃ ≥ 0`. -/
  ξ₃_nonneg : 0 ≤ P.ξ₃
  /-- `φ ≥ 0`. -/
  φ_nonneg : 0 ≤ P.φ
  /-- `ρ ≥ 0`. -/
  ρ_nonneg : 0 ≤ P.ρ
  /-- `γ ≥ 0`. -/
  γ_nonneg : 0 ≤ P.γ
  /-- `ω ≥ 0`. -/
  ω_nonneg : 0 ≤ P.ω

/-- **Diffusion coefficients.** The vector `(d_S, d_I, d_C, d_A)`; the diffusion operator is
`M z = (d_S ΔS, d_I ΔI, d_C ΔC, d_A ΔA)`.

Source: H. Zine, A. El Adraoui, D. F. M. Torres, AIMS Mathematics 7 (2022), arXiv:2207.02527,
Section 4, the operator `A`. -/
def diffusion : Fin 4 → ℝ := ![P.dS, P.dI, P.dC, P.dA]

/-- **Force of infection factor.** `Φ(z) = I + η_C C + η_A A` at the state point
`z = (S, I, C, A)`.

Source: H. Zine, A. El Adraoui, D. F. M. Torres, AIMS Mathematics 7 (2022), arXiv:2207.02527,
system (3.2). -/
def force (z : Fin 4 → ℝ) : ℝ := z 1 + P.ηC * z 2 + P.ηA * z 3

/-- **Reaction terms of the SICA system.** At the treatment intensity `u` and the state point
`z = (S, I, C, A)`, the vector
`(Λ - β Φ S - μ S + u I, β Φ S - ξ₃ I + γ A + ω C - u I, φ I - ξ₂ C, ρ I - ξ₁ A)` with
`Φ = I + η_C C + η_A A` (`Params.force`).

Source: H. Zine, A. El Adraoui, D. F. M. Torres, AIMS Mathematics 7 (2022), arXiv:2207.02527,
system (3.2). -/
def reaction (u : ℝ) (z : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![P.Λ - P.β * P.force z * z 0 - P.μ * z 0 + u * z 1,
    P.β * P.force z * z 0 - P.ξ₃ * z 1 + P.γ * z 3 + P.ω * z 2 - u * z 1,
    P.φ * z 1 - P.ξ₂ * z 2,
    P.ρ * z 1 - P.ξ₁ * z 3]

/-- **Jacobian of the reaction terms.** At the treatment intensity `u` and the state point
`z = (S, I, C, A)`, with `Φ = I + η_C C + η_A A`, the matrix
`F(z, u) = [[-β Φ - μ, -β S + u, -β η_C S, -β η_A S],
[β Φ, β S - ξ₃ - u, β η_C S + ω, β η_A S + γ], [0, φ, -ξ₂, 0], [0, ρ, 0, -ξ₁]]` of the partial
derivatives of `Params.reaction u` at `z` (`reaction_add`).

Source: H. Zine, A. El Adraoui, D. F. M. Torres, AIMS Mathematics 7 (2022), arXiv:2207.02527,
Theorem 3 (the matrix `F`, written there without the derivatives of `β Φ S` in `I`, `C`, `A`
and of `± u I` in `I`). -/
def jacobian (u : ℝ) (z : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-P.β * P.force z - P.μ, -P.β * z 0 + u, -P.β * P.ηC * z 0, -P.β * P.ηA * z 0;
    P.β * P.force z, P.β * z 0 - P.ξ₃ - u, P.β * P.ηC * z 0 + P.ω, P.β * P.ηA * z 0 + P.γ;
    0, P.φ, -P.ξ₂, 0;
    0, P.ρ, 0, -P.ξ₁]

end Params

/-- **Derivative of the reaction terms in the treatment.** At the state point
`z = (S, I, C, A)`, the vector `R(z) = (I, -I, 0, 0)`, the derivative of `Params.reaction u z` in
`u` (`reaction_add_control`).

Source: H. Zine, A. El Adraoui, D. F. M. Torres, AIMS Mathematics 7 (2022), arXiv:2207.02527,
Theorem 3 (the vector `R`, printed there with the opposite sign). -/
def controlDeriv (z : Fin 4 → ℝ) : Fin 4 → ℝ := ![z 1, -z 1, 0, 0]

/-! ### Strong solutions -/

/-- **Strong solution of a diagonal reaction–diffusion system with Neumann conditions.** For
diffusion coefficients `d : Fin 4 → ℝ`, a reaction field `G(t, x, w)` (`G t x w`), a time `t₀` and
data `w₀`, the family `w : Fin 4 → ℝ → ℝ² → ℝ` solves `∂ₜwᵢ = dᵢ Δwᵢ + Gᵢ(t, x, w)` in
`Q = (0, T) × Ω` with `∂_ν wᵢ = 0` on `(0, T) × ∂Ω` and `w(t₀) = w₀` when there are time
derivatives `wtᵢ` and Laplacians `Lwᵢ` such that, for each `i`:

* `wᵢ ∈ C([0, T]; L²(Ω))` (`MemCSobolev 0`) and `wᵢ(t₀) = w₀ᵢ` almost everywhere on `Ω`;
* `wᵢ ∈ L²(0, T; H²(Ω))` (`MemLqSobolev 2 2 2`), and `wtᵢ ∈ L²(Q)` is the weak time derivative
  of `wᵢ` on `Q` (`IsWeakTimeDerivOn`), so `wᵢ ∈ W^{1,2}(0, T; L²(Ω))`;
* for almost every `t ∈ (0, T)`, `wᵢ(t)` satisfies the weak homogeneous Neumann condition
  (`HasZeroNormalDerivOn`) and `Lwᵢ(t)` is its weak Laplacian on `Ω` (`IsWeakLaplacianOn`);
* `wtᵢ = dᵢ Lwᵢ + Gᵢ(t, x, w(t, x))` almost everywhere on `Q`.

Source: H. Zine, A. El Adraoui, D. F. M. Torres, AIMS Mathematics 7 (2022), arXiv:2207.02527,
Section 4, the abstract form (4.1) `∂ₜz = A z + g(t, z)`, the domain `D(A)` and Theorem 1 (strong
solutions in `W^{1,2}([0, T]; H(Ω))` with components in `L²(0, T; H²(Ω))`). -/
def IsStrongSolution (Ω : Set (E 2)) (T : ℝ) (d : Fin 4 → ℝ)
    (G : ℝ → E 2 → (Fin 4 → ℝ) → Fin 4 → ℝ) (t₀ : ℝ) (w₀ : Fin 4 → E 2 → ℝ)
    (w : Fin 4 → ℝ → E 2 → ℝ) : Prop :=
  ∃ wt Lw : Fin 4 → ℝ → E 2 → ℝ, ∀ i,
    MemCSobolev 0 T Ω (w i) ∧ w i t₀ =ᵐ[volume.restrict Ω] w₀ i ∧
    MemLqSobolev 2 2 2 T Ω (w i) ∧ IsWeakTimeDerivOn T Ω (w i) (wt i) ∧
    MemLp (uncurry (wt i)) 2 (volume.restrict (cylinder T Ω)) ∧
    (∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      HasZeroNormalDerivOn Ω (w i t) ∧ IsWeakLaplacianOn Ω (w i t) (Lw i t)) ∧
    ∀ᵐ p ∂(volume.restrict (cylinder T Ω)),
      wt i p.1 p.2 = d i * Lw i p.1 p.2 + G p.1 p.2 (fun j => w j p.1 p.2) i

/-- **State of the SICA system.** For the treatment `u` and the initial data
`z₀ = (S₀, I₀, C₀, A₀)`, `z = (S, I, C, A)` is a strong solution (`IsStrongSolution`) of
`∂ₜz = M z + g(u, z)` with homogeneous Neumann conditions and `z(0) = z₀`, where `M` has the
diffusion coefficients `Params.diffusion` and `g` is `Params.reaction`.

Source: H. Zine, A. El Adraoui, D. F. M. Torres, AIMS Mathematics 7 (2022), arXiv:2207.02527,
system (3.2), (4.1) and Theorem 1. -/
def IsState (P : Params) (Ω : Set (E 2)) (T : ℝ) (u : ℝ → E 2 → ℝ) (z₀ : Fin 4 → E 2 → ℝ)
    (z : Fin 4 → ℝ → E 2 → ℝ) : Prop :=
  IsStrongSolution Ω T P.diffusion (fun t x w => P.reaction (u t x) w) 0 z₀ z

/-- **Linearized SICA system.** For the treatment `u` with state `z` and a direction `v`, `Z` is a
strong solution (`IsStrongSolution`) of
`∂ₜZ = M Z + F(z, u) Z + v R(z)` with homogeneous Neumann conditions and `Z(0) = 0`, where `M`
has the diffusion coefficients `Params.diffusion`, `F` is `Params.jacobian` and `R` is
`controlDeriv`, all evaluated at `(t, x)`.

Source: H. Zine, A. El Adraoui, D. F. M. Torres, AIMS Mathematics 7 (2022), arXiv:2207.02527,
Theorem 3. -/
def IsLinearizedState (P : Params) (Ω : Set (E 2)) (T : ℝ) (u : ℝ → E 2 → ℝ)
    (z : Fin 4 → ℝ → E 2 → ℝ) (v : ℝ → E 2 → ℝ) (Z : Fin 4 → ℝ → E 2 → ℝ) : Prop :=
  IsStrongSolution Ω T P.diffusion
    (fun t x w =>
      P.jacobian (u t x) (fun j => z j t x) *ᵥ w + v t x • controlDeriv fun j => z j t x)
    0 0 Z

/-- **Adjoint SICA system.** For the weight `a`, the treatment `u` and its state `z`,
`p = (p₀, p₁, p₂, p₃)` solves the backward system
`-∂ₜp - M p - F(z, u)ᵀ p = (0, a, 0, 0)` with homogeneous Neumann conditions and `p(T) = 0`, that
is, `p` is a strong solution (`IsStrongSolution`) of `∂ₜp = -M p - (F(z, u)ᵀ p + (0, a, 0, 0))`
with value `0` at time `T`, where `M` has the diffusion coefficients `Params.diffusion` and `F` is
`Params.jacobian`.

Source: H. Zine, A. El Adraoui, D. F. M. Torres, AIMS Mathematics 7 (2022), arXiv:2207.02527,
the adjoint system (6.1), with `D*Dψ = (0, a, 0, 0)`, and Lemma 4. -/
def IsAdjointState (P : Params) (Ω : Set (E 2)) (T a : ℝ) (u : ℝ → E 2 → ℝ)
    (z : Fin 4 → ℝ → E 2 → ℝ) (p : Fin 4 → ℝ → E 2 → ℝ) : Prop :=
  IsStrongSolution Ω T (-P.diffusion)
    (fun t x w => -((P.jacobian (u t x) (fun j => z j t x))ᵀ *ᵥ w + ![0, a, 0, 0])) T 0 p

/-! ### The control problem -/

/-- **Admissible treatments.** `U_ad = {u ∈ L²(Q) | 0 ≤ u ≤ 1 almost everywhere on Q}` for
`Q = (0, T) × Ω`.

Source: H. Zine, A. El Adraoui, D. F. M. Torres, AIMS Mathematics 7 (2022), arXiv:2207.02527,
(4.2). -/
def admissibleControls (T : ℝ) (Ω : Set (E 2)) : Set (ℝ → E 2 → ℝ) :=
  {u | MemLp (uncurry u) 2 (volume.restrict (cylinder T Ω)) ∧
    ∀ᵐ p ∂(volume.restrict (cylinder T Ω)), u p.1 p.2 ∈ Icc 0 1}

/-- **Cost of a treatment program.** For weights `a, b`, the density `I` of infected individuals
and the treatment `u`, `J = ∫_Q a I + (b / 2) ∫_Q u²` over `Q = (0, T) × Ω`.

Source: H. Zine, A. El Adraoui, D. F. M. Torres, AIMS Mathematics 7 (2022), arXiv:2207.02527,
the objective functional (5.1) (with `‖u‖²` the square of the norm of `L²(Q)`). -/
noncomputable def cost (T : ℝ) (Ω : Set (E 2)) (a b : ℝ) (I u : ℝ → E 2 → ℝ) : ℝ :=
  (∫ p in cylinder T Ω, a * I p.1 p.2) + b / 2 * ∫ p in cylinder T Ω, u p.1 p.2 ^ 2

/-- **Optimal pair.** For the initial data `z₀` and weights `a, b`, the treatment `u ∈ U_ad` with
state `z` (`IsState`) is optimal when `J(z, u) ≤ J(w, v)` (`cost`, with `I = z 1`) for every
`v ∈ U_ad` and every state `w` of `v`.

Source: H. Zine, A. El Adraoui, D. F. M. Torres, AIMS Mathematics 7 (2022), arXiv:2207.02527,
Section 5, the problem of minimizing (5.1) subject to (3.2), and Theorem 2. -/
def IsOptimalPair (P : Params) (Ω : Set (E 2)) (T : ℝ) (z₀ : Fin 4 → E 2 → ℝ) (a b : ℝ)
    (u : ℝ → E 2 → ℝ) (z : Fin 4 → ℝ → E 2 → ℝ) : Prop :=
  u ∈ admissibleControls T Ω ∧ IsState P Ω T u z₀ z ∧
    ∀ v ∈ admissibleControls T Ω, ∀ w, IsState P Ω T v z₀ w →
      cost T Ω a b (z 1) u ≤ cost T Ω a b (w 1) v

/-- **Norm of `W^{1,2}(0, T; L²(Ω))`.** `‖f‖_{L²(Q)} + ‖∂ₜf‖_{L²(Q)}`, with `‖∂ₜf‖_{L²(Q)}` the
infimum over the weak time derivatives of `f` on `Q` (`timeDerivNorm 0`, `⊤` if there is none).

Source: H. Zine, A. El Adraoui, D. F. M. Torres, AIMS Mathematics 7 (2022), arXiv:2207.02527,
Theorem 1 (the bound on `‖∂ₜzᵢ‖_{L²(Q)}`) and Theorem 3 (the space `W^{1,2}([0, T], H(Ω))`). -/
noncomputable def w12Norm (T : ℝ) (Ω : Set (E 2)) (f : ℝ → E 2 → ℝ) : ℝ≥0∞ :=
  eLpNorm (uncurry f) 2 (volume.restrict (cylinder T Ω)) + timeDerivNorm 0 T Ω f

/-! ### The reaction terms and their derivatives -/

/-- **Exact expansion of the reaction terms.** For every treatment intensity `u` and state points
`z, w`, `g(u, z + w) = g(u, z) + F(z, u) w + (-β Φ(w) w₀, β Φ(w) w₀, 0, 0)` with
`Φ(w) = w₁ + η_C w₂ + η_A w₃`: the remainder is quadratic in `w`, so `Params.jacobian u z` is the
derivative of `Params.reaction u` at `z`.

Source: H. Zine, A. El Adraoui, D. F. M. Torres, AIMS Mathematics 7 (2022), arXiv:2207.02527,
system (3.2) and Theorem 3. -/
theorem reaction_add (P : Params) (u : ℝ) (z w : Fin 4 → ℝ) :
    P.reaction u (z + w) = P.reaction u z + P.jacobian u z *ᵥ w +
      ![-(P.β * P.force w * w 0), P.β * P.force w * w 0, 0, 0] := by
  ext i
  fin_cases i <;>
    simp [Params.reaction, Params.jacobian, Params.force, dotProduct, Fin.sum_univ_four] <;>
    ring

/-- **The reaction terms are affine in the treatment.** For every state point `z` and treatment
intensities `u, v`, `g(u + v, z) = g(u, z) + v R(z)` with `R(z) = (I, -I, 0, 0)`
(`controlDeriv`).

Source: H. Zine, A. El Adraoui, D. F. M. Torres, AIMS Mathematics 7 (2022), arXiv:2207.02527,
system (3.2) and Theorem 3. -/
theorem reaction_add_control (P : Params) (u v : ℝ) (z : Fin 4 → ℝ) :
    P.reaction (u + v) z = P.reaction u z + v • controlDeriv z := by
  ext i
  fin_cases i <;> simp [Params.reaction, controlDeriv] <;> ring

/-! ### Admissible treatments and the projection formula -/

/-- **The admissible treatments form a convex set.** `U_ad` is convex in the space of functions on
`ℝ × ℝ²`.

Source: H. Zine, A. El Adraoui, D. F. M. Torres, AIMS Mathematics 7 (2022), arXiv:2207.02527,
proof of Theorem 5 ("`U_ad` is convex"). -/
theorem convex_admissibleControls (T : ℝ) (Ω : Set (E 2)) :
    Convex ℝ (admissibleControls T Ω) := by
  intro u hu v hv s t hs ht hst
  refine ⟨?_, ?_⟩
  · have h : uncurry (s • u + t • v) = s • uncurry u + t • uncurry v := rfl
    rw [h]
    exact (hu.1.const_smul s).add (hv.1.const_smul t)
  · filter_upwards [hu.2, hv.2] with p hpu hpv
    exact convex_Icc 0 1 hpu hpv hs ht hst

/-- **Projection form of the variational inequality on `[0, 1]`.** For `b > 0` and real `h`,
`u ∈ [0, 1]` satisfies `(b u + h) (v - u) ≥ 0` for every `v ∈ [0, 1]` exactly when
`u = min(1, max(0, -h / b))`, the projection of `-h / b` onto `[0, 1]`.

Source: H. Zine, A. El Adraoui, D. F. M. Torres, AIMS Mathematics 7 (2022), arXiv:2207.02527,
proof of Theorem 5 and (6.2). -/
theorem variationalInequality_iff {b h u : ℝ} (hb : 0 < b) :
    (u ∈ Icc (0 : ℝ) 1 ∧ ∀ v ∈ Icc (0 : ℝ) 1, 0 ≤ (b * u + h) * (v - u)) ↔
      u = min 1 (max 0 (-h / b)) := by
  have hh : h = -(b * (-h / b)) := by field_simp
  generalize -h / b = c at hh ⊢
  subst hh
  have key : ∀ v, (b * u + -(b * c)) * (v - u) = b * ((u - c) * (v - u)) := fun v => by ring
  simp only [key]
  constructor
  · rintro ⟨⟨hu0, hu1⟩, hv⟩
    have h0 : 0 ≤ (u - c) * (0 - u) := nonneg_of_mul_nonneg_right
      (by simpa [mul_comm] using hv 0 ⟨le_rfl, zero_le_one⟩) hb
    have h1 : 0 ≤ (u - c) * (1 - u) := nonneg_of_mul_nonneg_right
      (by simpa [mul_comm] using hv 1 ⟨zero_le_one, le_rfl⟩) hb
    rcases hu0.eq_or_lt with rfl | hu0'
    · have hc : c ≤ 0 := by nlinarith
      rw [max_eq_left hc, min_eq_right zero_le_one]
    rcases hu1.eq_or_lt with rfl | hu1'
    · have hc : 1 ≤ c := by nlinarith
      rw [max_eq_right (by linarith), min_eq_left hc]
    · have hle : u - c ≤ 0 := by nlinarith
      have hge : 0 ≤ u - c := by nlinarith
      rw [max_eq_right (by linarith), min_eq_right (by linarith)]
      linarith
  · rintro rfl
    refine ⟨⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩, fun v ⟨hv0, hv1⟩ => ?_⟩
    refine mul_nonneg hb.le ?_
    rcases le_total c 0 with hc | hc
    · rw [max_eq_left hc, min_eq_right zero_le_one]
      nlinarith
    rcases le_total c 1 with hc1 | hc1
    · rw [max_eq_right hc, min_eq_right hc1]
      simp
    · rw [max_eq_right hc, min_eq_left hc1]
      nlinarith

/-! ### Non-vacuity -/

/-- **The unit disc is a `C^{2,α}` domain.** For every exponent `α`, the open unit disc of `ℝ²`
satisfies `IsC2AlphaDomain α`, with defining function `ρ(x) = ‖x‖² - 1`, whose second derivative
is constant.

Source: H. Zine, A. El Adraoui, D. F. M. Torres, AIMS Mathematics 7 (2022), arXiv:2207.02527,
Theorem 1 (the hypothesis on `Ω`). -/
theorem isC2AlphaDomain_ball (α : ℝ≥0) : IsC2AlphaDomain α (Metric.ball (0 : E 2) 1) := by
  have hd : ∀ x : E 2, HasFDerivAt (fun x : E 2 => ‖x‖ ^ 2 - 1) (2 • innerSL ℝ x) x :=
    fun x => (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const 1
  have hD : fderiv ℝ (fun x : E 2 => ‖x‖ ^ 2 - 1) = fun x => (2 • innerSL ℝ : E 2 →L[ℝ] _) x := by
    funext x
    rw [(hd x).fderiv]
    rfl
  refine ⟨(convex_ball 0 1).isConnected (Metric.nonempty_ball.2 one_pos), Metric.isBounded_ball,
    fun x => ‖x‖ ^ 2 - 1, (contDiff_norm_sq ℝ).sub contDiff_const, ⟨0, ?_⟩, ?_, ?_⟩
  · rw [hD]
    have h2 : fderiv ℝ (fun x : E 2 => (2 • innerSL ℝ : E 2 →L[ℝ] E 2 →L[ℝ] ℝ) x) =
        fun _ => (2 • innerSL ℝ : E 2 →L[ℝ] E 2 →L[ℝ] ℝ) := by
      funext x
      exact ContinuousLinearMap.fderiv _
    rw [h2]
    exact HolderWith.const
  · ext x
    simp only [mem_ball_zero_iff, mem_ofPred_eq, sub_neg]
    constructor
    · intro h
      nlinarith [norm_nonneg x]
    · intro h
      nlinarith [norm_nonneg x]
  · intro x hx
    rw [(hd x).fderiv]
    intro h0
    have h1 : (2 • innerSL ℝ x : E 2 →L[ℝ] ℝ) x = (0 : E 2 →L[ℝ] ℝ) x := by rw [h0]
    have h2 : (2 • innerSL ℝ x : E 2 →L[ℝ] ℝ) x = 2 * ‖x‖ ^ 2 := by simp
    have hx1 : ‖x‖ ^ 2 = 1 := by linarith
    rw [h2, hx1] at h1
    norm_num at h1

/-- **The zero function solves the homogeneous problems.** If the reaction field vanishes at the
zero state point for all `(t, x)`, then `w = 0` is a strong solution with zero data at any time
`t₀`, for any diffusion coefficients.

Source: H. Zine, A. El Adraoui, D. F. M. Torres, AIMS Mathematics 7 (2022), arXiv:2207.02527,
(4.1) and Theorem 1. -/
theorem isStrongSolution_zero (Ω : Set (E 2)) (T : ℝ) (d : Fin 4 → ℝ)
    {G : ℝ → E 2 → (Fin 4 → ℝ) → Fin 4 → ℝ} (hG : ∀ t x, G t x 0 = 0) (t₀ : ℝ) :
    IsStrongSolution Ω T d G t₀ 0 0 := by
  refine ⟨0, 0, fun i => ⟨memCSobolev_zero 0 T Ω, ae_of_all _ fun _ => rfl,
    memLqSobolev_zero 2 2 2 T Ω, isWeakTimeDerivOn_zero T Ω, MemLp.zero,
    ae_of_all _ fun _ => ⟨hasZeroNormalDerivOn_zero Ω, isWeakLaplacianOn_zero Ω⟩,
    ae_of_all _ fun p => ?_⟩⟩
  have h := congrFun (hG p.1 p.2) i
  simp only [Pi.zero_apply] at h ⊢
  rw [show (fun _ : Fin 4 => (0 : ℝ)) = 0 from rfl, h]
  ring

/-- **The disease-free zero state without recruitment.** If `Λ = 0`, then `z = 0` is a state for
every treatment `u` and the initial data `z₀ = 0`.

Source: H. Zine, A. El Adraoui, D. F. M. Torres, AIMS Mathematics 7 (2022), arXiv:2207.02527,
system (3.2). -/
theorem isState_zero (P : Params) (hΛ : P.Λ = 0) (Ω : Set (E 2)) (T : ℝ) (u : ℝ → E 2 → ℝ) :
    IsState P Ω T u 0 0 :=
  isStrongSolution_zero Ω T _ (fun t x => by
    ext i
    fin_cases i <;> simp [Params.reaction, Params.force, hΛ]) 0

/-- **The linearized system in the zero direction.** For every treatment `u` and state field `z`,
`Z = 0` solves the linearized system in the direction `v = 0`.

Source: H. Zine, A. El Adraoui, D. F. M. Torres, AIMS Mathematics 7 (2022), arXiv:2207.02527,
Theorem 3. -/
theorem isLinearizedState_zero (P : Params) (Ω : Set (E 2)) (T : ℝ) (u : ℝ → E 2 → ℝ)
    (z : Fin 4 → ℝ → E 2 → ℝ) : IsLinearizedState P Ω T u z 0 0 :=
  isStrongSolution_zero Ω T _ (fun t x => by simp) 0

/-- **The adjoint system with zero weight.** For every treatment `u` and state field `z`, `p = 0`
solves the adjoint system with weight `a = 0`.

Source: H. Zine, A. El Adraoui, D. F. M. Torres, AIMS Mathematics 7 (2022), arXiv:2207.02527,
the adjoint system (6.1). -/
theorem isAdjointState_zero (P : Params) (Ω : Set (E 2)) (T : ℝ) (u : ℝ → E 2 → ℝ)
    (z : Fin 4 → ℝ → E 2 → ℝ) : IsAdjointState P Ω T 0 u z 0 :=
  isStrongSolution_zero Ω T _ (fun t x => by
    ext i
    fin_cases i <;> simp) T

end Domains.Biology.Epidemiology.ReactionDiffusionSICA
