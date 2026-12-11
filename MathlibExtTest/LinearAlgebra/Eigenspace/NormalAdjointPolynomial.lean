/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Eigenspace.NormalAdjointPolynomial
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.NormNum

open Module Polynomial Complex Matrix LinearMap
open scoped ComplexConjugate

noncomputable section

private abbrev e (n : ℕ) := toMatrixOrthonormal (EuclideanSpace.basisFun (Fin n) ℂ)

private abbrev d : Fin 4 → ℂ := ![0, 1, I, I]
private abbrev T := (e 4).symm (diagonal d)

-- The normal operator has repeated eigenvalue i as well as 0 and 1. Conjugation on these
-- nodes is neither the identity nor a scalar multiple of it.
example : ∃ p : ℂ[X], adjoint T = aeval T p ∧ p.eval 0 = 0 ∧ p.eval 1 = 1 ∧ p.eval I = -I := by
  have hn : IsStarNormal T := by
    refine ⟨?_⟩; change star T * T = T * star T; apply (e 4).injective
    change (e 4) (star T * T) = (e 4) (T * star T)
    simp only [map_mul, map_star, T, StarAlgEquiv.apply_symm_apply, star_eq_conjTranspose,
      diagonal_conjTranspose, diagonal_mul_diagonal]
    congr 1; funext j; exact mul_comm ..
  obtain ⟨p, hp⟩ := (isStarNormal_iff_exists_adjoint_eq_aeval T).mp hn
  have hmat := congrArg (fun S => e 4 S) hp
  change e 4 (star T) = e 4 (aeval T p) at hmat
  rw [map_star, ← aeval_algHom_apply (e 4), show e 4 T = diagonal d from (e 4).apply_symm_apply _]
    at hmat
  change star (diagonal d) = aeval ((diagonalAlgHom ℂ) d) p at hmat
  rw [aeval_algHom_apply] at hmat
  have hval (j : Fin 4) : p.eval (d j) = conj (d j) := by
    have entry := congrFun (congrFun hmat j) j
    simpa only [star_eq_conjTranspose, diagonal_conjTranspose, diagonalAlgHom_apply,
      diagonal_apply_eq, aeval_pi_apply₂, coe_aeval_eq_eval, Pi.star_apply,
      Complex.star_def] using entry.symm
  exact ⟨p, hp, by simpa [d] using hval 0, by simpa [d] using hval 1, by simpa [d] using hval 2⟩

-- The elementary matrix E₀₁ and its adjoint multiply to different coordinate projections.
-- No polynomial, of any degree, can give this adjoint.
example : let T := (e 2).symm (single 0 1 (1 : ℂ))
    ¬ ∃ p : ℂ[X], adjoint T = aeval T p := by
  intro T h
  have hn := (isStarNormal_iff_exists_adjoint_eq_aeval T).mpr h
  have hmat := congrArg (fun S => e 2 S) hn.star_comm_self.eq
  change e 2 (star T * T) = e 2 (T * star T) at hmat
  simp only [map_mul, map_star, T, StarAlgEquiv.apply_symm_apply, star_eq_conjTranspose,
    conjTranspose_single, star_one, single_mul_single_same, one_mul] at hmat
  have entry := congrFun (congrFun hmat 0) 0
  norm_num [Matrix.single] at entry
