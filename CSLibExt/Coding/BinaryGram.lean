/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Binary Gram factorization after a diagonal correction

For a symmetric square matrix over `ZMod 2`, a diagonal correction makes it the row Gram matrix
of an invertible lower triangular matrix with ones on the diagonal.

## References

* Scott Aaronson and Daniel Gottesman, *Improved simulation of stabilizer circuits*,
  arXiv:quant-ph/0406196v5, Section VI, Lemma 7 and its proof (the corrected version).
  https://arxiv.org/abs/quant-ph/0406196v5
  Published as Physical Review A **70** (2004), 052328,
  https://doi.org/10.1103/PhysRevA.70.052328
-/

public section

namespace Cslib.CodingTheory

open scoped Matrix

/-- **A symmetric binary matrix plus a diagonal is a Gram matrix.**
For every symmetric `n × n` matrix `A` over `ZMod 2`, there are diagonal entries `d` and an
invertible lower triangular matrix `M` with ones on the diagonal such that
`A + Matrix.diagonal d = M * Mᵀ`. The statement includes `n = 0`.

This is Lemma 7 and the choice of factor in its proof, Section VI of Scott Aaronson and
Daniel Gottesman, *Improved simulation of stabilizer circuits*, in the corrected version
arXiv:quant-ph/0406196v5. -/
theorem exists_diagonal_add_eq_mul_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2))
    (hA : A.IsSymm) :
    ∃ (d : Fin n → ZMod 2) (M : Matrix (Fin n) (Fin n) (ZMod 2)),
      M.IsLowerTriangular ∧ (∀ i, M i i = 1) ∧ IsUnit M ∧ A + Matrix.diagonal d = M * Mᵀ := by
  suffices ∃ (d : Fin n → ZMod 2) (M : Matrix (Fin n) (Fin n) (ZMod 2)),
      M.IsLowerTriangular ∧ (∀ i, M i i = 1) ∧ A + Matrix.diagonal d = M * Mᵀ by
    obtain ⟨d, M, hLower, hDiag, hGram⟩ := this
    refine ⟨d, M, hLower, hDiag, M.isUnit_iff_isUnit_det.mpr ?_, hGram⟩
    rw [Matrix.det_of_isLowerTriangular M hLower]
    simp [hDiag]
  induction n with
  | zero =>
    exact ⟨0, 1, (by intro i; exact i.elim0), (fun i ↦ i.elim0), Subsingleton.elim _ _⟩
  | succ n ih =>
    -- Fix the first row to (1, 0, …, 0) and subtract the first column's Gram contribution.
    let v (i : Fin n) := A i.succ 0
    let B : Matrix (Fin n) (Fin n) (ZMod 2) := Matrix.of fun i j ↦
      A i.succ j.succ - v i * v j
    have hB : B.IsSymm := Matrix.IsSymm.ext fun i j ↦ by
      simp only [B, Matrix.of_apply, hA.apply i.succ j.succ, mul_comm (v j) (v i)]
    obtain ⟨d, L, hLower, hDiag, hGram⟩ := ih B hB
    let M : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2) := Matrix.of <|
      Fin.cons (Fin.cons 1 0) fun i ↦ Fin.cons (v i) (L i)
    refine ⟨Fin.cons (1 - A 0 0) d, M, ?_, ?_, ?_⟩
    · intro i j
      refine Fin.cases (Fin.cases ?_ fun j ↦ ?_) (fun i ↦ Fin.cases ?_ fun j ↦ ?_) i j
      · simp
      · simp [M]
      · exact fun hij ↦ (Fin.not_lt_zero _ hij).elim
      · exact fun hij ↦ hLower (Fin.succ_lt_succ_iff.mp hij)
    · intro i
      refine Fin.cases ?_ (fun i ↦ ?_) i
      · simp [M]
      · simpa [M] using hDiag i
    · ext i j
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ]
      refine Fin.cases (Fin.cases ?_ fun j ↦ ?_) (fun i ↦ Fin.cases ?_ fun j ↦ ?_) i j
      · simp [M, add_sub_cancel]
      · simp [M, v, Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero j).symm, hA.apply j.succ 0]
      · simp [M, v]
      · have h := congrFun (congrFun hGram i) j
        simp only [Matrix.add_apply, B, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
          at h
        have hd : Matrix.diagonal (Fin.cons (1 - A 0 0) d) i.succ j.succ =
            Matrix.diagonal d i j := by
          simp [Matrix.diagonal_apply, Fin.succ_inj]
        simp only [M, Matrix.of_apply, Fin.cons_succ, Fin.cons_zero, hd, ← h]
        rw [← add_assoc, add_comm (v i * v j), sub_add_cancel]

end Cslib.CodingTheory
