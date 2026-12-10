/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Factorization.NMF
public import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

namespace Cslib.MachineLearning.NMF

open Finset
open scoped BigOperators

open Matrix

/-- **Squared distances separate two matrix ranks.** Given $n\ge3$ distinct real numbers,
form the matrix of their pairwise squared differences. Its real rank is three, whereas its
nonnegative rank $r$ satisfies $2^r\ge n$.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity*](https://yehudayoff.net.technion.ac.il/files/2016/03/book.pdf),
author draft dated 2016-02-22, Chapter 2, example following Fact 2.20, p. 42.
The size assumption ensures the asserted ordinary rank is attained. -/
theorem squared_distance_rank_gap {n : ℕ} (hn : 3 ≤ n) (x : Fin n ↪ ℝ) :
    let M : Matrix (Fin n) (Fin n) ℝ := fun i j => (x i - x j)^2
    M.rank = 3 ∧ n ≤ 2 ^ nonnegRank M := by
  classical
  intro M
  let W : Matrix (Fin n) (Fin 3) ℝ := fun i => ![x i ^ 2,-2*x i,1]
  let H : Matrix (Fin 3) (Fin n) ℝ := fun i j => (![1,x j,x j^2] : Fin 3 → ℝ) i
  have prod : W * H = M := by
    ext i j; rw [Matrix.mul_apply,Fin.sum_univ_three]; simp [W,H,M]; ring
  have upper : M.rank ≤ 3 := by rw [← prod]; exact (rank_mul_le_left ..).trans (rank_le_width _)
  let e := Fin.castLEEmb hn
  have det : (M.submatrix e e).det =
      2 * (x (e 0) - x (e 1))^2 * (x (e 0) - x (e 2))^2 * (x (e 1) - x (e 2))^2 := by
    have val (i j : Fin 3) : (M.submatrix e e) i j = (x (e i) - x (e j))^2 := rfl
    rw [Matrix.det_fin_three]; simp only [val]; ring
  have ne {i j : Fin 3} (h : i ≠ j) : x (e i) - x (e j) ≠ 0 :=
    sub_ne_zero.mpr fun eq => h (e.injective (x.injective eq))
  have nd : (M.submatrix e e).det ≠ 0 := by
    rw [det]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (pow_ne_zero _ (ne (by decide)))) (pow_ne_zero _ (ne (by decide))))
      (pow_ne_zero _ (ne (by decide)))
  refine ⟨le_antisymm upper (by simpa [rank_of_det_ne_zero nd] using M.rank_submatrix_le e e), ?_⟩
  obtain ⟨A,B,ha,hb,eq⟩ := exists_mul_eq_nonnegRank (X := M) fun i j => sq_nonneg _
  let code (i : Fin n) := univ.filter (fun k => 0 < A i k)
  have inj : Function.Injective code := by
    intro i j same
    by_contra ne
    have pos : 0 < M i j := sq_pos_of_ne_zero (sub_ne_zero.mpr (x.injective.ne ne))
    rw [← eq,Matrix.mul_apply,
      sum_pos_iff_of_nonneg (fun k _ => mul_nonneg (ha i k) (hb k j))] at pos
    obtain ⟨k,_,hk⟩ := pos
    obtain ⟨ai,bj⟩ := (mul_pos_iff.mp hk).resolve_right (fun h => (ha i k).not_gt h.1)
    have mem : k ∈ code j := same ▸ (show k ∈ code i from mem_filter.mpr ⟨mem_univ _,ai⟩)
    have strictly := mul_pos (mem_filter.mp mem).2 bj
    have le := single_le_sum (s := univ) (f := fun r => A j r * B r j)
      (fun r _ => mul_nonneg (ha j r) (hb r j)) (mem_univ k)
    rw [← Matrix.mul_apply,eq] at le
    have zero : M j j = 0 := by simp [M]
    linarith
  simpa using Fintype.card_le_of_injective code inj

end Cslib.MachineLearning.NMF
