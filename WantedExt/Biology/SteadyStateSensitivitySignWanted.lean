/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Group.PosPart
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Basic
public import MathlibExt.Dynamics.PolynomialNetworks.Deficiency
public import Domains.Biology.Dynamics.SiphonPersistence

/-!
# Structural sign test for steady-state sensitivities

State-independent sign constraints on the steady-state sensitivity of a
chemical reaction network, computed from stoichiometry sign patterns alone.
-/

@[expose] public section

namespace WantedExt.Biology.SteadyStateSensitivitySignWanted

open scoped BigOperators
open MathlibExt.Biology.Dynamics.ComplexBalanced
open WantedExt.Biology.Biophysics.SiphonPersistenceWanted

/-- The reactant stoichiometry `A j k = N.src k j` of species `j` in reaction `k`,
as reals. Entries are nonnegative (`reactantStoich_nonneg`). -/
def ReactantStoich {ns nr : ℕ} (N : ReactionNetwork (Fin ns) (Fin nr)) :
    Matrix (Fin ns) (Fin nr) ℝ :=
  fun j k => (N.src k j : ℝ)

/-- The stoichiometry matrix `Γ j k = stoich N j k`, that is products minus
reactants (`stoichMatrix_eq_prod_sub_src`). -/
def StoichMatrix {ns nr : ℕ} (N : ReactionNetwork (Fin ns) (Fin nr)) :
    Matrix (Fin ns) (Fin nr) ℝ :=
  fun j k => stoich N j k

/-- Reactant stoichiometries are nonnegative. -/
theorem reactantStoich_nonneg {ns nr : ℕ} (N : ReactionNetwork (Fin ns) (Fin nr))
    (j : Fin ns) (k : Fin nr) : 0 ≤ ReactantStoich N j k :=
  Nat.cast_nonneg _

/-- The stoichiometry matrix is products minus reactants: `Γ = B - A`. -/
theorem stoichMatrix_eq_prod_sub_src {ns nr : ℕ}
    (N : ReactionNetwork (Fin ns) (Fin nr)) (j : Fin ns) (k : Fin nr) :
    StoichMatrix N j k = (N.prod k j : ℝ) - ReactantStoich N j k :=
  rfl

/-- Strict positivity of a state: every species concentration is positive. -/
def PosState {ns : ℕ} (x : Fin ns → ℝ) : Prop := ∀ j, 0 < x j

/-- Reactant-monotonicity axiom: at every positive state, each kinetics-Jacobian
entry is positive, respectively zero, exactly when the matching reactant
stoichiometry is: `0 < J x k j ↔ 0 < A j k` and `J x k j = 0 ↔ A j k = 0`. -/
def ReactantMonotone {ns nr : ℕ} (A : Matrix (Fin ns) (Fin nr) ℝ)
    (J : (Fin ns → ℝ) → Matrix (Fin nr) (Fin ns) ℝ) : Prop :=
  ∀ x, PosState x → ∀ j k,
    ((0 < J x k j ↔ 0 < A j k) ∧ (J x k j = 0 ↔ A j k = 0))

/-- The constraint Jacobian has entries of constant sign on positive states:
`Real.sign (G x i j) = Real.sign (G y i j)` for all positive `x` and `y`. -/
def ConstSignJac {ns nc : ℕ}
    (G : (Fin ns → ℝ) → Matrix (Fin nc) (Fin ns) ℝ) : Prop :=
  ∀ x y, PosState x → PosState y → ∀ i j,
    Real.sign (G x i j) = Real.sign (G y i j)

/-- `J x` is the Jacobian matrix of `f` at the state `x`: the Fréchet derivative of
`f` at `x` is the continuous linear map of `Matrix.toLin' (J x)`. -/
def IsJacobianOf {n m : ℕ} (f : (Fin n → ℝ) → (Fin m → ℝ))
    (J : (Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ)
    (x : Fin n → ℝ) : Prop :=
  HasFDerivAt f (LinearMap.toContinuousLinearMap (Matrix.toLin' (J x))) x

/-- Steady-state sensitivity along the curve `x`: coordinate-wise derivative
`S lam j = deriv (fun t => x t j) lam`. -/
noncomputable def Sens {ns : ℕ} (x : ℝ → (Fin ns → ℝ)) (lam : ℝ) :
    Fin ns → ℝ :=
  fun j => deriv (fun t => x t j) lam

/-- XNOR sign condition: either `σᵢ πᵢ = 0` for all `i`, or there are indices
of both strict signs: `(∃ i, 0 < σ i * π i) ↔ (∃ j, σ j * π j < 0)`. -/
def XnorSign {ns : ℕ} (σ π : Fin ns → ℝ) : Prop :=
  (∃ i, 0 < σ i * π i) ↔ (∃ j, σ j * π j < 0)

/-- Membership in the row space of `Γ`: `v = ν * Γ` for some row vector `ν`. -/
def InRowSpace {ns nr : ℕ} (Γ : Matrix (Fin ns) (Fin nr) ℝ)
    (v : Fin nr → ℝ) : Prop :=
  ∃ ν : Fin ns → ℝ, v = Matrix.vecMul ν Γ

/-- The set `𝒱_G`: row-space vectors whose positive or negative part vanishes
against every reactant-stoichiometry row: for every species `j`,
`(∑ k, (v k)⁺ * A j k) = 0` or `(∑ k, (v k)⁻ * A j k) = 0`. -/
def InVG {ns nr : ℕ} (Γ : Matrix (Fin ns) (Fin nr) ℝ)
    (A : Matrix (Fin ns) (Fin nr) ℝ) (v : Fin nr → ℝ) : Prop :=
  InRowSpace Γ v ∧
    ∀ j, (∑ k, (v k)⁺ * A j k) = 0 ∨
      (∑ k, (v k)⁻ * A j k) = 0

/-- Entrywise `{0, 1}` sign pattern `αbar` of the reactant stoichiometry:
`αbar k j = Real.sign (A j k)`, which for nonnegative `A` is `1` exactly where
`A` is nonzero. -/
noncomputable def AbarSign {ns nr : ℕ} (A : Matrix (Fin ns) (Fin nr) ℝ) :
    Matrix (Fin nr) (Fin ns) ℝ :=
  fun k j => Real.sign (A j k)

/-- The set `𝒮_G`: sign vectors of the row space of `Γ` whose positive or
negative part vanishes against every column of `αbar`: for each `j`,
`(∑ k, (s k)⁺ * αbar k j) = 0` or `(∑ k, (s k)⁻ * αbar k j) = 0`. -/
def InSG {ns nr : ℕ} (Γ : Matrix (Fin ns) (Fin nr) ℝ)
    (A : Matrix (Fin ns) (Fin nr) ℝ) (s : Fin nr → ℝ) : Prop :=
  (∃ v, InRowSpace Γ v ∧ s = Real.sign ∘ v) ∧
    ∀ j, (∑ k, (s k)⁺ * AbarSign A k j) = 0 ∨
      (∑ k, (s k)⁻ * AbarSign A k j) = 0

/-- State-dependent sign constraints `Σ(x)`: signs `Real.sign ∘ (v * R'(x))` over the
row space of `Γ`, plus signs of the constraint-Jacobian rows. -/
def InSigma {ns nr nc : ℕ} (Γ : Matrix (Fin ns) (Fin nr) ℝ)
    (J : (Fin ns → ℝ) → Matrix (Fin nr) (Fin ns) ℝ)
    (G : (Fin ns → ℝ) → Matrix (Fin nc) (Fin ns) ℝ)
    (x : Fin ns → ℝ) (σ : Fin ns → ℝ) : Prop :=
  (∃ v, InRowSpace Γ v ∧ σ = Real.sign ∘ Matrix.vecMul v (J x)) ∨
    (∃ i, σ = Real.sign ∘ (fun j => G x i j))

/-- State-independent constraints `Σ₀'`: signs `Real.sign ∘ (v * Aᵀ)` for `v ∈ 𝒱_G`. -/
def InSigma0' {ns nr : ℕ} (Γ : Matrix (Fin ns) (Fin nr) ℝ)
    (A : Matrix (Fin ns) (Fin nr) ℝ) (σ : Fin ns → ℝ) : Prop :=
  ∃ v, InVG Γ A v ∧ σ = Real.sign ∘ Matrix.vecMul v (Matrix.transpose A)

/-- Combinatorial constraints `Σ₀`: signs `Real.sign ∘ (s * αbar)` for `s ∈ 𝒮_G`. -/
def InSigma0 {ns nr : ℕ} (Γ : Matrix (Fin ns) (Fin nr) ℝ)
    (A : Matrix (Fin ns) (Fin nr) ℝ) (σ : Fin ns → ℝ) : Prop :=
  ∃ s, InSG Γ A s ∧ σ = Real.sign ∘ Matrix.vecMul s (AbarSign A)

/-- Structural sign test for steady-state sensitivities of the chemical reaction
network `N` with reactant-monotone kinetics `R`, steady-state constraints `g`, and a
positive curve `x` of steady states over the open parameter set `Λ` with
`field N R (x(λ)) = 0` and `g(x(λ)) = 0`, differentiable on `Λ`.
The reactant stoichiometry `N.src` is nonnegative, the stoichiometry matrix is
`Γ = B - A`, `J` is the Jacobian matrix of `R` and `G` the Jacobian matrix of `g` at
every positive state, and the entries of `G` have constant sign on positive states.
Key lemma: the sensitivity `S(λ) = dx/dλ` lies in the nullspace of `f'` and
of `g'`, so its sign `π = Real.sign ∘ S(λ)` satisfies the XNOR condition for every
`σ ∈ Σ(x(λ))`. State-independent constraints: (1) nonnegative combinations of
reactant stoichiometries and of kinetics-Jacobian columns vanish, respectively
are positive, together; (2) for row-space vectors in `𝒱_G` the sign of
`v * R'(x)` equals the sign of `v * Aᵀ` at every positive state, so
`Σ₀' ⊆ Σ(x)`; (3) the combinatorial version: sign vectors in `𝒮_G` match
`𝒱_G` exactly and give `Real.sign ∘ (v * Aᵀ) = Real.sign ∘ (s * αbar)`, so
`Σ₀ ⊆ ⋂_λ Σ(x(λ))` is computable from sign patterns alone. Consequence: every
feasible `π` satisfies the XNOR conjunction over `Σ₀` and the constant signs
of the rows of `g'`, sieving the `3 ^ ns` candidate sign vectors.

Source: E. D. Sontag, "A technique for determining the signs of sensitivities
of steady states in chemical reaction networks", IET Systems Biology 8(6) (2014)
251–267, doi:10.1049/iet-syb.2014.0025, Lemma 1 (§2.2), Lemmas 2–4,
Proposition 1 and Corollary 1 (§3.1–3.3); preprint arXiv:1312.7538 (2013),
https://doi.org/10.48550/arXiv.1312.7538. -/
public theorem_wanted steadyStateSensitivitySignTest (ns nr nc : ℕ)
    (N : ReactionNetwork (Fin ns) (Fin nr))
    (R : (Fin ns → ℝ) → (Fin nr → ℝ))
    (J : (Fin ns → ℝ) → Matrix (Fin nr) (Fin ns) ℝ)
    (hJ : ReactantMonotone (ReactantStoich N) J)
    (hJR : ∀ x, PosState x → IsJacobianOf R J x)
    (g : (Fin ns → ℝ) → (Fin nc → ℝ))
    (G : (Fin ns → ℝ) → Matrix (Fin nc) (Fin ns) ℝ)
    (hG : ConstSignJac G)
    (hGg : ∀ x, PosState x → IsJacobianOf g G x)
    (Λ : Set ℝ) (hΛ : IsOpen Λ)
    (x : ℝ → (Fin ns → ℝ)) (hx : ∀ lam ∈ Λ, PosState (x lam))
    (hxd : DifferentiableOn ℝ x Λ)
    (hf : ∀ lam ∈ Λ, field N R (x lam) = 0)
    (hg : ∀ lam ∈ Λ, g (x lam) = 0) :
    (∀ lam ∈ Λ, Matrix.mulVec (StoichMatrix N * J (x lam)) (Sens x lam) = 0 ∧
      Matrix.mulVec (G (x lam)) (Sens x lam) = 0) ∧
    (∀ lam ∈ Λ, ∀ σ, InSigma (StoichMatrix N) J G (x lam) σ →
      XnorSign σ (Real.sign ∘ Sens x lam)) ∧
    (∀ (xx : Fin ns → ℝ), PosState xx → ∀ (ρ : Fin nr → ℝ),
      (∀ k, 0 ≤ ρ k) → ∀ j,
        (((∑ k, ρ k * ReactantStoich N j k) = 0 ↔
          (∑ k, ρ k * J xx k j) = 0) ∧
          (0 < (∑ k, ρ k * ReactantStoich N j k) ↔
            0 < (∑ k, ρ k * J xx k j)))) ∧
    (∀ v, InVG (StoichMatrix N) (ReactantStoich N) v → ∀ (xx : Fin ns → ℝ),
      PosState xx →
      (Real.sign ∘ Matrix.vecMul v (J xx)) =
        (Real.sign ∘ Matrix.vecMul v (Matrix.transpose (ReactantStoich N)))) ∧
    (∀ (xx : Fin ns → ℝ), PosState xx → ∀ σ,
      InSigma0' (StoichMatrix N) (ReactantStoich N) σ →
        InSigma (StoichMatrix N) J G xx σ) ∧
    (∀ v, InRowSpace (StoichMatrix N) v →
      (InSG (StoichMatrix N) (ReactantStoich N) (Real.sign ∘ v) ↔
        InVG (StoichMatrix N) (ReactantStoich N) v)) ∧
    (∀ v, InRowSpace (StoichMatrix N) v →
      InVG (StoichMatrix N) (ReactantStoich N) v →
      (Real.sign ∘ Matrix.vecMul v (Matrix.transpose (ReactantStoich N))) =
        (Real.sign ∘ Matrix.vecMul (Real.sign ∘ v)
          (AbarSign (ReactantStoich N)))) ∧
    (∀ σ, InSigma0 (StoichMatrix N) (ReactantStoich N) σ → ∀ lam ∈ Λ,
      InSigma (StoichMatrix N) J G (x lam) σ) ∧
    (∀ lam ∈ Λ, ∀ σ,
      (InSigma0 (StoichMatrix N) (ReactantStoich N) σ ∨
        (∃ i, σ = Real.sign ∘ (fun j => G (x lam) i j))) →
        XnorSign σ (Real.sign ∘ Sens x lam))

end WantedExt.Biology.SteadyStateSensitivitySignWanted
