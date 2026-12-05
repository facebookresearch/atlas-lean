/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Basic

/-!
# Structural sign test for steady-state sensitivities

State-independent sign constraints on the steady-state sensitivity of a
chemical reaction network, computed from stoichiometry sign patterns alone.
-/

@[expose] public section

namespace WantedExt.Biology.SteadyStateSensitivitySignWanted

open scoped BigOperators

/-- Positive part of a real number. -/
def PosPart (a : ℝ) : ℝ := max a 0

/-- Negative part of a real number. -/
def NegPart (a : ℝ) : ℝ := max (-a) 0

/-- Entrywise sign of a real vector, with values in `{-1, 0, 1}`. -/
noncomputable def SignVec {n : ℕ} (v : Fin n → ℝ) : Fin n → ℝ :=
  fun i => Real.sign (v i)

/-- Strict positivity of a state: every species concentration is positive. -/
def PosState {ns : ℕ} (x : Fin ns → ℝ) : Prop := ∀ j, 0 < x j

/-- Reactant-monotonicity axiom: at every positive state, each kinetics-Jacobian
entry is positive, respectively zero, exactly when the matching reactant
stoichiometry is. -/
def ReactantMonotone {ns nr : ℕ} (A : Matrix (Fin ns) (Fin nr) ℝ)
    (J : (Fin ns → ℝ) → Matrix (Fin nr) (Fin ns) ℝ) : Prop :=
  ∀ x, PosState x → ∀ j k,
    ((0 < J x k j ↔ 0 < A j k) ∧ (J x k j = 0 ↔ A j k = 0))

/-- The constraint Jacobian has entries of constant sign on positive states. -/
def ConstSignJac {ns nc : ℕ}
    (G : (Fin ns → ℝ) → Matrix (Fin nc) (Fin ns) ℝ) : Prop :=
  ∀ x y, PosState x → PosState y → ∀ i j,
    Real.sign (G x i j) = Real.sign (G y i j)

/-- `J x` is the Jacobian matrix of the kinetics `R` at the state `x`. -/
def IsKineticsJac {ns nr : ℕ} (R : (Fin ns → ℝ) → (Fin nr → ℝ))
    (J : (Fin ns → ℝ) → Matrix (Fin nr) (Fin ns) ℝ)
    (x : Fin ns → ℝ) : Prop :=
  HasFDerivAt R (LinearMap.toContinuousLinearMap (Matrix.toLin' (J x))) x

/-- `G x` is the Jacobian matrix of the constraints `g` at the state `x`. -/
def IsConstraintJac {ns nc : ℕ} (g : (Fin ns → ℝ) → (Fin nc → ℝ))
    (G : (Fin ns → ℝ) → Matrix (Fin nc) (Fin ns) ℝ)
    (x : Fin ns → ℝ) : Prop :=
  HasFDerivAt g (LinearMap.toContinuousLinearMap (Matrix.toLin' (G x))) x

/-- Steady-state dynamics `f(x) = Γ * R(x)`. -/
def Dyn {ns nr : ℕ} (Γ : Matrix (Fin ns) (Fin nr) ℝ)
    (R : (Fin ns → ℝ) → (Fin nr → ℝ)) : (Fin ns → ℝ) → (Fin ns → ℝ) :=
  fun x => Matrix.mulVec Γ (R x)

/-- Steady-state sensitivity along the curve `x`: coordinate-wise derivative
`S(λ) = dx/dλ`. -/
noncomputable def Sens {ns : ℕ} (x : ℝ → (Fin ns → ℝ)) (lam : ℝ) :
    Fin ns → ℝ :=
  fun j => deriv (fun t => x t j) lam

/-- XNOR sign condition: either `σᵢ πᵢ = 0` for all `i`, or there are indices
of both strict signs. -/
def XnorSign {ns : ℕ} (σ π : Fin ns → ℝ) : Prop :=
  (∃ i, 0 < σ i * π i) ↔ (∃ j, σ j * π j < 0)

/-- Membership in the row space of `Γ`: `v = ν * Γ` for some row vector `ν`. -/
def InRowSpace {ns nr : ℕ} (Γ : Matrix (Fin ns) (Fin nr) ℝ)
    (v : Fin nr → ℝ) : Prop :=
  ∃ ν : Fin ns → ℝ, v = Matrix.vecMul ν Γ

/-- The set `𝒱_G`: row-space vectors whose positive or negative part vanishes
against every reactant-stoichiometry row. -/
def InVG {ns nr : ℕ} (Γ : Matrix (Fin ns) (Fin nr) ℝ)
    (A : Matrix (Fin ns) (Fin nr) ℝ) (v : Fin nr → ℝ) : Prop :=
  InRowSpace Γ v ∧
    ∀ j, (∑ k, PosPart (v k) * A j k) = 0 ∨
      (∑ k, NegPart (v k) * A j k) = 0

/-- Entrywise `{0, 1}` sign pattern `αbar` of the reactant stoichiometry:
`1` exactly where `A` is nonzero. -/
noncomputable def AbarSign {ns nr : ℕ} (A : Matrix (Fin ns) (Fin nr) ℝ) :
    Matrix (Fin nr) (Fin ns) ℝ :=
  fun k j => if A j k = 0 then 0 else 1

/-- The set `𝒮_G`: sign vectors of the row space of `Γ` whose positive or
negative part vanishes against every column of `αbar`. -/
def InSG {ns nr : ℕ} (Γ : Matrix (Fin ns) (Fin nr) ℝ)
    (A : Matrix (Fin ns) (Fin nr) ℝ) (s : Fin nr → ℝ) : Prop :=
  (∃ v, InRowSpace Γ v ∧ s = SignVec v) ∧
    ∀ j, (∑ k, PosPart (s k) * AbarSign A k j) = 0 ∨
      (∑ k, NegPart (s k) * AbarSign A k j) = 0

/-- State-dependent sign constraints `Σ(x)`: signs of `v * R'(x)` over the row
space of `Γ`, plus signs of the constraint-Jacobian rows. -/
def InSigma {ns nr nc : ℕ} (Γ : Matrix (Fin ns) (Fin nr) ℝ)
    (J : (Fin ns → ℝ) → Matrix (Fin nr) (Fin ns) ℝ)
    (G : (Fin ns → ℝ) → Matrix (Fin nc) (Fin ns) ℝ)
    (x : Fin ns → ℝ) (σ : Fin ns → ℝ) : Prop :=
  (∃ v, InRowSpace Γ v ∧ σ = SignVec (Matrix.vecMul v (J x))) ∨
    (∃ i, σ = SignVec (fun j => G x i j))

/-- State-independent constraints `Σ₀'`: signs of `v * Aᵀ` for `v ∈ 𝒱_G`. -/
def InSigma0' {ns nr : ℕ} (Γ : Matrix (Fin ns) (Fin nr) ℝ)
    (A : Matrix (Fin ns) (Fin nr) ℝ) (σ : Fin ns → ℝ) : Prop :=
  ∃ v, InVG Γ A v ∧ σ = SignVec (Matrix.vecMul v (Matrix.transpose A))

/-- Combinatorial constraints `Σ₀`: signs of `s * αbar` for `s ∈ 𝒮_G`. -/
def InSigma0 {ns nr : ℕ} (Γ : Matrix (Fin ns) (Fin nr) ℝ)
    (A : Matrix (Fin ns) (Fin nr) ℝ) (σ : Fin ns → ℝ) : Prop :=
  ∃ s, InSG Γ A s ∧ σ = SignVec (Matrix.vecMul s (AbarSign A))

/-- Structural sign test for steady-state sensitivities of a chemical reaction
network with reactant-monotone kinetics `R`, stoichiometry matrix `Γ`,
steady-state constraints `g`, and a smooth positive curve `x` of steady states
over the open parameter set `Λ` with `Γ * R(x(λ)) = 0` and `g(x(λ)) = 0`.
Key lemma: the sensitivity `S(λ) = dx/dλ` lies in the nullspace of `f'` and
of `g'`, so its sign `π = sign S(λ)` satisfies the XNOR condition for every
`σ ∈ Σ(x(λ))`. State-independent constraints: (1) nonnegative combinations of
reactant stoichiometries and of kinetics-Jacobian columns vanish, respectively
are positive, together; (2) for row-space vectors in `𝒱_G` the sign of
`v * R'(x)` equals the sign of `v * Aᵀ` at every positive state, so
`Σ₀' ⊆ Σ(x)`; (3) the combinatorial version: sign vectors in `𝒮_G` match
`𝒱_G` exactly and give `sign (v * Aᵀ) = sign (s * αbar)`, so
`Σ₀ ⊆ ⋂_λ Σ(x(λ))` is computable from sign patterns alone. Consequence: every
feasible `π` satisfies the XNOR conjunction over `Σ₀` and the constant signs
of the rows of `g'`, sieving the `3 ^ ns` candidate sign vectors.

Source: E. D. Sontag, "A technique for determining the signs of sensitivities
of steady states in chemical reaction networks", arXiv:1312.7538 (2013),
https://doi.org/10.48550/arXiv.1312.7538. -/
public theorem_wanted steadyStateSensitivitySignTest (ns nr nc : ℕ)
    (A : Matrix (Fin ns) (Fin nr) ℝ) (hA : ∀ j k, 0 ≤ A j k)
    (Γ : Matrix (Fin ns) (Fin nr) ℝ)
    (R : (Fin ns → ℝ) → (Fin nr → ℝ))
    (J : (Fin ns → ℝ) → Matrix (Fin nr) (Fin ns) ℝ)
    (hJ : ReactantMonotone A J)
    (hJR : ∀ x, PosState x → IsKineticsJac R J x)
    (g : (Fin ns → ℝ) → (Fin nc → ℝ))
    (G : (Fin ns → ℝ) → Matrix (Fin nc) (Fin ns) ℝ)
    (hG : ConstSignJac G)
    (hGg : ∀ x, PosState x → IsConstraintJac g G x)
    (Λ : Set ℝ) (hΛ : IsOpen Λ)
    (x : ℝ → (Fin ns → ℝ)) (hx : ∀ lam ∈ Λ, PosState (x lam))
    (hxd : DifferentiableOn ℝ x Λ)
    (hf : ∀ lam ∈ Λ, Dyn Γ R (x lam) = 0)
    (hg : ∀ lam ∈ Λ, g (x lam) = 0) :
    (∀ lam ∈ Λ, Matrix.mulVec (Γ * J (x lam)) (Sens x lam) = 0 ∧
      Matrix.mulVec (G (x lam)) (Sens x lam) = 0) ∧
    (∀ lam ∈ Λ, ∀ σ, InSigma Γ J G (x lam) σ →
      XnorSign σ (SignVec (Sens x lam))) ∧
    (∀ (xx : Fin ns → ℝ), PosState xx → ∀ (ρ : Fin nr → ℝ),
      (∀ k, 0 ≤ ρ k) → ∀ j,
        (((∑ k, ρ k * A j k) = 0 ↔ (∑ k, ρ k * J xx k j) = 0) ∧
          (0 < (∑ k, ρ k * A j k) ↔ 0 < (∑ k, ρ k * J xx k j)))) ∧
    (∀ v, InVG Γ A v → ∀ (xx : Fin ns → ℝ), PosState xx →
      SignVec (Matrix.vecMul v (J xx)) =
        SignVec (Matrix.vecMul v (Matrix.transpose A))) ∧
    (∀ (xx : Fin ns → ℝ), PosState xx → ∀ σ,
      InSigma0' Γ A σ → InSigma Γ J G xx σ) ∧
    (∀ v, InRowSpace Γ v → (InSG Γ A (SignVec v) ↔ InVG Γ A v)) ∧
    (∀ v, InRowSpace Γ v → InVG Γ A v →
      SignVec (Matrix.vecMul v (Matrix.transpose A)) =
        SignVec (Matrix.vecMul (SignVec v) (AbarSign A))) ∧
    (∀ σ, InSigma0 Γ A σ → ∀ lam ∈ Λ, InSigma Γ J G (x lam) σ) ∧
    (∀ lam ∈ Λ, ∀ σ,
      (InSigma0 Γ A σ ∨ (∃ i, σ = SignVec (fun j => G (x lam) i j))) →
        XnorSign σ (SignVec (Sens x lam)))

end WantedExt.Biology.SteadyStateSensitivitySignWanted
