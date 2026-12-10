/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog

/-!
# Stochastic density-dependent matrix population models

A structured population of `n` classes evolves by `X_{t+1} = A(X_t, ξ_{t+1}) X_t`, where
`A(x, e)` is the projection matrix at population state `x` in environment `e` and `ξ_t` is the
environment at time `t`. This file defines the trajectory of the model and, at a fixed
population state `x`, the matrix product `A(x, ξ_t) ⋯ A(x, ξ_1)` and the logarithm of its norm.

## Main definitions

* `Domains.Biology.Dynamics.StochasticMatrixModel.matProduct`: the fixed-density product.
* `Domains.Biology.Dynamics.StochasticMatrixModel.logNormMatProduct`: its log-norm in `EReal`.
* `Domains.Biology.Dynamics.StochasticMatrixModel.traj`: the trajectory of the model.

## References

* S. J. Schreiber, *A dynamical trichotomy for structured populations experiencing positive
  density-dependence in stochastic environments*, arXiv:1701.08443v1, Section 2.
-/

@[expose] public section

namespace Domains.Biology.Dynamics.StochasticMatrixModel

open scoped Matrix ENNReal

attribute [local instance] Matrix.linftyOpNormedAddCommGroup

/-- **Fixed-density matrix product.** The product `A(x,ξ_t) ⋯ A(x,ξ_1)` (the identity for
`t = 0`). -/
def matProduct {n : ℕ} {E Ω : Type*}
    (A : (Fin n → ℝ) → E → Matrix (Fin n) (Fin n) ℝ)
    (ξ : ℕ → Ω → E) (x : Fin n → ℝ) : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ
  | 0, _ => 1
  | t + 1, ω => A x (ξ (t + 1) ω) * matProduct A ξ x t ω

/-- **Log-norm of the fixed-density product.** `log ‖A(x,ξ_t) ⋯ A(x,ξ_1)‖` in `EReal` (equal to
`-∞` when the product is zero), for the `ℓ∞` operator norm. -/
noncomputable def logNormMatProduct {n : ℕ} {E Ω : Type*}
    (A : (Fin n → ℝ) → E → Matrix (Fin n) (Fin n) ℝ)
    (ξ : ℕ → Ω → E) (x : Fin n → ℝ) (t : ℕ) (ω : Ω) : EReal :=
  ENNReal.log (‖matProduct A ξ x t ω‖₊ : ℝ≥0∞)

/-- **Population trajectory.** The trajectory `X_{t+1} = A(X_t, ξ_{t+1}) X_t` from the initial
state `x` (`X_0 = x`). -/
def traj {n : ℕ} {E Ω : Type*}
    (A : (Fin n → ℝ) → E → Matrix (Fin n) (Fin n) ℝ)
    (ξ : ℕ → Ω → E) (x : Fin n → ℝ) : ℕ → Ω → (Fin n → ℝ)
  | 0, _ => x
  | t + 1, ω => (A (traj A ξ x t ω) (ξ (t + 1) ω)) *ᵥ (traj A ξ x t ω)

theorem matProduct_zero {n : ℕ} {E Ω : Type*} (A : (Fin n → ℝ) → E → Matrix (Fin n) (Fin n) ℝ)
    (ξ : ℕ → Ω → E) (x : Fin n → ℝ) (ω : Ω) : matProduct A ξ x 0 ω = 1 := rfl

theorem matProduct_succ {n : ℕ} {E Ω : Type*} (A : (Fin n → ℝ) → E → Matrix (Fin n) (Fin n) ℝ)
    (ξ : ℕ → Ω → E) (x : Fin n → ℝ) (t : ℕ) (ω : Ω) :
    matProduct A ξ x (t + 1) ω = A x (ξ (t + 1) ω) * matProduct A ξ x t ω := rfl

theorem traj_zero {n : ℕ} {E Ω : Type*} (A : (Fin n → ℝ) → E → Matrix (Fin n) (Fin n) ℝ)
    (ξ : ℕ → Ω → E) (x : Fin n → ℝ) (ω : Ω) : traj A ξ x 0 ω = x := rfl

theorem traj_succ {n : ℕ} {E Ω : Type*} (A : (Fin n → ℝ) → E → Matrix (Fin n) (Fin n) ℝ)
    (ξ : ℕ → Ω → E) (x : Fin n → ℝ) (t : ℕ) (ω : Ω) :
    traj A ξ x (t + 1) ω = A (traj A ξ x t ω) (ξ (t + 1) ω) *ᵥ traj A ξ x t ω := rfl

/-- **Trajectory of a density-independent model.** When the projection matrix does not depend
on the population state, the trajectory is the fixed-density product applied to the initial
state. -/
theorem traj_eq_matProduct_mulVec {n : ℕ} {E Ω : Type*} (B : E → Matrix (Fin n) (Fin n) ℝ)
    (ξ : ℕ → Ω → E) (x : Fin n → ℝ) (t : ℕ) (ω : Ω) :
    traj (fun _ => B) ξ x t ω = matProduct (fun _ => B) ξ x t ω *ᵥ x := by
  induction t with
  | zero => simp [traj, matProduct]
  | succ t ih => rw [traj_succ, matProduct_succ, ih, Matrix.mulVec_mulVec]

end Domains.Biology.Dynamics.StochasticMatrixModel
