/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Algebraic.MatrixMultiplicationExponent
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import MathlibExt.LinearAlgebra.Matrix.RankManifold
import MathlibExt.LinearAlgebra.Matrix.RankAddGeneral
import MathlibExt.LinearAlgebra.Matrix.RankMinors
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Ring

/-! # Strassen's commutator obstruction to small border rank -/

public section
namespace Cslib.Complexity.Algebraic
namespace StrassenCommutator
open Matrix MatrixMultiplicationExponent

private abbrev Idx (n : ℕ) := (Fin n ⊕ Fin n) ⊕ Fin n
private abbrev Slice (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
private abbrev Array₃ (n : ℕ) := Fin 3 → Slice n

-- A permutation and change of block signs put the slice A in two diagonal positions.
private noncomputable def flat {n : ℕ} (T : Array₃ n) : Matrix (Idx n) (Idx n) ℂ :=
  fromBlocks (fromBlocks (T 0) 0 0 (T 0)) (fromRows (T 1) (T 2)) (fromCols (T 2) (-T 1)) 0

private lemma continuous_flat (n : ℕ) : Continuous (flat (n := n)) := by
  apply continuous_pi; rintro ((i|i)|i) <;> apply continuous_pi <;> rintro ((j|j)|j) <;>
    simp only [flat, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, fromRows_apply_inl, fromRows_apply_inr, fromCols_apply_inl,
      fromCols_apply_inr] <;> fun_prop

private lemma flat_add {n : ℕ} (S T : Array₃ n) : flat (S + T) = flat S + flat T := by
  ext ((i|i)|i) ((j|j)|j) <;> simp [flat, add_comm]

private def tag {n : ℕ} : Idx n → Fin 3 := Sum.elim (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)) (fun _ ↦ 2)
private def rowIdx {n : ℕ} : Idx n → Fin n := Sum.elim (Sum.elim id id) id

private abbrev termArray {n : ℕ} (t : RankOneTrilinearTerm ℂ (Fin 3) (Fin n) (Fin n)) : Array₃ n :=
  fun a ↦ of fun i j ↦ t.eval a i j

private lemma pure_bound {n : ℕ} (t : RankOneTrilinearTerm ℂ (Fin 3) (Fin n) (Fin n)) :
    (flat (termArray t)).rank ≤ 2 := by
  let a := t.left 0
  let b := t.left 1
  let c := t.left 2
  let D : Matrix (Fin 3) (Fin 3) ℂ := !![a, 0, b; 0, a, c; c, -b, 0]
  have sing : D.det = 0 := by simp [D, det_fin_three]; ring
  have low : D.rank ≤ 2 := by
    by_contra! big
    have full : LinearMap.range D.mulVecLin = ⊤ := Submodule.eq_top_of_finrank_eq (by
      change D.rank = Module.finrank ℂ (Fin 3 → ℂ); simp only [Module.finrank_fin_fun]
      have := D.rank_le_width; omega)
    have unit := (isUnit_iff_isUnit_det D).mp
      (mulVec_surjective_iff_isUnit.mp (LinearMap.range_eq_top.mp full))
    exact unit.ne_zero sing
  let L : Matrix (Idx n) (Fin 3) ℂ := of fun i j ↦ if tag i = j then t.middle (rowIdx i) else 0
  let R : Matrix (Fin 3) (Idx n) ℂ := of fun i j ↦ if i = tag j then t.right (rowIdx j) else 0
  have fac : flat (termArray t) = L * D * R := by
    ext ((i | i) | i) ((j | j) | j) <;>
      simp [flat, termArray, fromBlocks, fromRows, fromCols, D, L, R, tag, rowIdx,
        Fin.sum_univ_three, Matrix.mul_apply, RankOneTrilinearTerm.eval, a, b, c,
        mul_comm, mul_assoc] <;> rfl
  rw [fac]; exact (rank_mul_le_left _ _).trans ((rank_mul_le_right L D).trans low)

private lemma exact_bound {n r : ℕ} {T : Array₃ n} (h : HasTrilinearRankAtMost T r) :
    (flat T).rank ≤ 2 * r := by
  obtain ⟨ts, size, entries⟩ := h
  let evalList (l : List (RankOneTrilinearTerm ℂ (Fin 3) (Fin n) (Fin n))) : Array₃ n :=
    fun a ↦ of fun i j ↦ (l.map fun t ↦ t.eval a i j).sum
  have sum_bound (l : List (RankOneTrilinearTerm ℂ (Fin 3) (Fin n) (Fin n))) :
      (flat (evalList l)).rank ≤ 2 * l.length := by
    induction l with
    | nil =>
      have z : evalList [] = 0 := by funext a i j; rfl
      have e : flat (0 : Array₃ n) = 0 := by ext ((i | i) | i) ((j | j) | j) <;> simp [flat]
      rw [z, e, rank_zero]; exact Nat.zero_le _
    | cons t l ih =>
      have e : evalList (t :: l) = termArray t + evalList l := by
        funext a i j; simp [evalList, termArray]
      rw [e, flat_add]; apply (rank_add_le _ _).trans
      have ht := pure_bound t; simp only [List.length_cons]; omega
  have e : T = evalList ts := by funext a i j; exact entries a i j
  rw [e]; exact (sum_bound ts).trans (Nat.mul_le_mul_left _ size)

-- A continuous linear block matrix is sufficient here: its minors extend across limits
-- even when every proposed approximating tensor has a singular first slice.
private lemma border_bound {n r : ℕ} {T : Array₃ n}
    (h : T ∈ closure {S : Array₃ n | HasTrilinearRankAtMost S r}) : (flat T).rank ≤ 2 * r := by
  by_contra! high
  obtain ⟨rows, cols, minor⟩ := (isGreatest_rank_minors (flat T)).1
  let f (S : Array₃ n) := ((flat S).submatrix rows cols).det
  have cont : Continuous f := ((continuous_flat n).matrix_submatrix rows cols).matrix_det
  have closed : IsClosed {S : Array₃ n | f S = 0} := isClosed_eq cont continuous_const
  have gone : {S : Array₃ n | HasTrilinearRankAtMost S r} ⊆ {S | f S = 0} := by
    intro S hs; change f S = 0; by_contra ne
    exact (not_le_of_gt high) ((le_rank_of_det_submatrix_ne_zero (flat S) rows cols ne).trans
      (exact_bound hs))
  exact minor (closure_minimal gone closed h)

private lemma schur {n : ℕ} (T : Array₃ n) (ha : IsUnit (T 0).det) :
    (flat T).rank = 2 * n + (T 1 * (T 0)⁻¹ * T 2 - T 2 * (T 0)⁻¹ * T 1).rank := by
  let A := T 0
  let D := fromBlocks A (0 : Slice n) 0 A
  have hd : IsUnit D.det := by
    rw [show D.det = A.det * A.det from det_fromBlocks_zero₂₁ ..]; exact ha.mul ha
  have inv : D⁻¹ = fromBlocks A⁻¹ (0 : Slice n) 0 A⁻¹ := by
    apply inv_eq_right_inv
    simp [D, fromBlocks_multiply, mul_nonsing_inv A ha, fromBlocks_one]
  change (fromBlocks D (fromRows _ _) (fromCols _ _) (0 : Slice n)).rank = _
  rw [rank_fromBlocks_of_isUnit_det _ _ _ _ hd, inv, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  simp only [Matrix.mul_zero, zero_add, add_zero, Matrix.neg_mul, zero_sub,
    neg_add_rev, neg_neg, Fintype.card_sum, Fintype.card_fin]
  simp [A, two_mul, sub_eq_add_neg]

end StrassenCommutator

open MatrixMultiplicationExponent StrassenCommutator in
/-- **Strassen's commutator bound for three matrix slices.** Let $A,B,C$ be the slices of a
complex $3\times n\times n$ tensor. If $A$ is invertible and the tensor has border rank at
most $r$, then $\operatorname{rank}(BA^{-1}C-CA^{-1}B)\le 2(r-n)$. Border rank at most $r$
means membership in the ordinary entrywise closure of sums of at most $r$ simple tensors.

Source: J. M. Landsberg and L. Manivel, *Generalizations of Strassen's equations for secant
varieties of Segre varieties*, Comm. Algebra 36 (2008), 405–422, read in
[arXiv:math/0601097v1](https://arxiv.org/pdf/math/0601097v1), §3.1, Theorem 3.1 and its proof,
p. 4; §3.2, p. 5, for the equivalent matrix expression. They attribute the bound to Strassen
[7] (not read) and state it for $3\le n\le r$ in this format. The cases $n\le2$ and $r<n$ are
proved here. -/
theorem strassen_commutator_rank_le {n r : ℕ} (T : Fin 3 → Matrix (Fin n) (Fin n) ℂ)
    (border : T ∈ closure {S : Fin 3 → Matrix (Fin n) (Fin n) ℂ | HasTrilinearRankAtMost S r})
    (ha : IsUnit (T 0).det) :
    (T 1 * (T 0)⁻¹ * T 2 - T 2 * (T 0)⁻¹ * T 1).rank ≤ 2 * (r - n) := by
  have h := border_bound border; rw [schur T ha] at h; omega

end Cslib.Complexity.Algebraic
