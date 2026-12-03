/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.KroneckerRank
import MathlibExt.LinearAlgebra.MatrixSpace.PencilRank
import MathlibExt.LinearAlgebra.MatrixSpace.Wong
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
A regular rational pencil with a singular base matrix and a genuine first Wong exit.
Its rank-one base matrix has a rank-two member, while an empty Kronecker amplification
has rank zero.
-/

open Matrix
open scoped Kronecker

noncomputable section

namespace PencilsBoundaryConsumer

private def base : Matrix (Fin 2) (Fin 2) ℚ := diagonal ![1, 0]
private def direction : Matrix (Fin 2) (Fin 2) ℚ := diagonal ![0, 1]
private def exitVector : Fin 2 → ℚ := ![0, 1]
private def pencil (t : ℚ) : Matrix (Fin 2) (Fin 2) ℚ := base + t • direction

private lemma base_mulVec (v : Fin 2 → ℚ) : base *ᵥ v = ![v 0, 0] := by
  ext i
  fin_cases i <;> simp [base, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma direction_exit : direction *ᵥ exitVector = exitVector := by
  ext i
  fin_cases i <;> simp [direction, exitVector, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma base_exit : base *ᵥ exitVector = 0 := by
  rw [base_mulVec]
  ext i
  fin_cases i <;> simp [exitVector]

private lemma exit_not_range : exitVector ∉ base.mulVecLin.range := by
  rintro ⟨v, hv⟩
  have h := congrFun hv (1 : Fin 2)
  simp [base_mulVec, exitVector] at h

private lemma base_rank : base.rank = 1 := by
  rw [base, Matrix.rank_diagonal, Fintype.card_subtype]
  have hfilter : Finset.univ.filter (fun i : Fin 2 => (![1, 0] : Fin 2 → ℚ) i ≠ 0) =
      {0} := by
    ext i
    fin_cases i <;> simp
  rw [hfilter]
  exact Finset.card_singleton 0

private lemma pencil_one : pencil 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pencil, base, direction]

-- At the zero parameter the pencil is singular; at one it has full rank.
example : (pencil 0).rank = 1 ∧ (pencil 1).rank = 2 := by
  constructor
  · simpa [pencil] using base_rank
  · rw [pencil_one, Matrix.rank_one]
    simp

-- The escaping vector is constructed from an actual generator of the matrix space.
example :
    exitVector ∈ LinearMap.secondWongSeq base.mulVecLin
      (Submodule.span ℚ {direction.mulVecLin}) 1 ∧
    exitVector ∉ base.mulVecLin.range := by
  constructor
  · rw [LinearMap.secondWongSeq_one]
    have hc : direction.mulVecLin ∈ Submodule.span ℚ {direction.mulVecLin} :=
      Submodule.subset_span (Set.mem_singleton _)
    have hv : exitVector ∈ base.mulVecLin.ker := by
      change base *ᵥ exitVector = 0
      exact base_exit
    have h := Submodule.apply_mem_map₂
      (LinearMap.id : ((Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ)) →ₗ[ℚ]
        ((Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ))) hc hv
    simpa only [LinearMap.id_apply, Matrix.mulVecLin_apply, direction_exit] using h
  · exact exit_not_range

-- A length-zero chain uses a nonzero exit vector; specialization also covers parameter zero.
example (t : ℚ) :
    pencil t *ᵥ (fun i : Fin 2 =>
      (Matrix.pencilChainPolynomial (k := 0) (fun _ : Fin 1 => exitVector) i).eval t) =
        t • exitVector := by
  have hstep : ∀ i : Fin 0,
      base *ᵥ (fun _ : Fin 1 => exitVector) i.succ =
        direction *ᵥ (fun _ : Fin 1 => exitVector) i.castSucc := by
    intro i
    exact Fin.elim0 i
  simpa only [pencil, Nat.zero_add, pow_zero, pow_one, one_mul, direction_exit] using
    Matrix.pencilChainPolynomial_eval_spec (k := 0) base direction
      (fun _ : Fin 1 => exitVector) base_exit hstep t

-- Tensoring the same rank-one matrix distinguishes nonempty and empty amplification.
example :
    (base ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℚ)).rank = 2 ∧
    (base ⊗ₖ (1 : Matrix (Fin 0) (Fin 0) ℚ)).rank = 0 := by
  constructor <;> rw [Matrix.rank_kronecker_one, base_rank] <;> simp

end PencilsBoundaryConsumer
