/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Eigenspace.UnimodularContraction
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Module Module.End LinearMap Matrix

noncomputable section

private lemma norm_eigenvalue_of_square_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {T : End ℂ E} (hT : T ^ 2 = 1) {μ : ℂ} (he : T.HasEigenvalue μ) :
    ‖μ‖ = 1 := by
  obtain ⟨v, hv⟩ := he.exists_hasEigenvector
  have hp : μ ^ 2 = 1 := by
    apply smul_left_injective ℂ hv.2
    change μ ^ 2 • v = (1 : ℂ) • v
    rw [one_smul]
    exact (hv.pow_apply 2).symm.trans (DFunLike.congr_fun hT v)
  have hn := congrArg norm hp
  rw [norm_pow, norm_one] at hn
  nlinarith [norm_nonneg μ]

-- A contractive involution is unitary even when both +1 and -1 occur.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (T : End ℂ E) (hT : T ^ 2 = 1) (hc : ∀ x, ‖T x‖ ≤ ‖x‖) : T ∈ unitary (End ℂ E) :=
  T.mem_unitary_of_contraction_of_forall_eigenvalue_norm_eq_one hc
    (fun _ => norm_eigenvalue_of_square_one hT)

-- The conclusion need not be the identity: multiplication by i satisfies both hypotheses.
example : let S : End ℂ ℂ := Complex.I • 1
    S ∈ unitary (End ℂ ℂ) ∧ S ≠ 1 := by
  intro S
  constructor
  · apply S.mem_unitary_of_contraction_of_forall_eigenvalue_norm_eq_one
    · intro x; simp [S]
    · intro μ hμ
      obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
      have hi : Complex.I = μ := smul_left_injective ℂ hv.2 hv.apply_eq_smul
      rw [← hi, Complex.norm_I]
  · intro h
    have h₁ := congrArg (fun f : End ℂ ℂ => (f 1).im) h
    norm_num [S] at h₁

-- This oblique involution still has all eigenvalues on the unit circle, but is not unitary.
private abbrev E := EuclideanSpace ℂ (Fin 2)
private abbrev e := toMatrixOrthonormal (EuclideanSpace.basisFun (Fin 2) ℂ)
private abbrev A : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 0, -1]
private abbrev T : End ℂ E := e.symm A

example : (∀ μ, T.HasEigenvalue μ → ‖μ‖ = 1) ∧ T ∉ unitary (End ℂ E) := by
  have hA : e T = A := e.apply_symm_apply _
  constructor
  · apply fun μ => norm_eigenvalue_of_square_one (T := T) ?_
    apply e.injective
    change e (T ^ 2) = e 1
    rw [map_pow, map_one, hA, sq]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, Matrix.mul_apply, Fin.sum_univ_two]
  · intro hu
    have hg := congrArg (fun S => e S) (Unitary.star_mul_self_of_mem hu)
    change e (star T * T) = e 1 at hg
    rw [map_mul, map_star, map_one, hA] at hg
    have entry := congrFun (congrFun hg 1) 1
    norm_num [A, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two] at entry
