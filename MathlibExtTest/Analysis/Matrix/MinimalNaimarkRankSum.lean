/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.MinimalNaimarkRankSum
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Trine effects, rank-two effects, and a zero outcome

A qubit trine needs three dilation coordinates rather than the six allowed by the general
outcome-count bound. Two equal rank-two effects need four coordinates, even though their
matrices coincide. A third, zero effect adds no dimension.
-/

open scoped ComplexOrder

namespace Matrix.Naimark.Examples

private abbrev Qubit := Matrix (Fin 2) (Fin 2) ℂ
private abbrev Row := Matrix (Fin 1) (Fin 2) ℂ
private noncomputable abbrev t : ℂ := (Real.sqrt 3 : ℝ)
private noncomputable def rows : Fin 3 → Row := ![!![2, 0], !![-1, t], !![-1, -t]]
private noncomputable def trine (i : Fin 3) : Qubit := (1 / 6 : ℂ) • ((rows i)ᴴ * rows i)

private lemma sixth : (0 : ℂ) ≤ 1 / 6 := by norm_num [Complex.le_def]
private lemma third_root : t * t = 3 := by
  rw [← pow_two]; exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)

private lemma trine_pos (i : Fin 3) : (trine i).PosSemidef :=
  (posSemidef_conjTranspose_mul_self _).smul sixth

private lemma trine_sum : ∑ i, trine i = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [Fin.sum_univ_succ, trine, rows, Matrix.mul_apply, conjTranspose_apply,
      Matrix.smul_apply, Matrix.one_apply, third_root, show (starRingEnd ℂ) t = t from
        Complex.conj_ofReal _, map_ofNat]

private lemma trine_rank (i : Fin 3) : (trine i).rank = 1 := by
  rw [trine, rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (by norm_num)),
    rank_conjTranspose_mul_self]
  let R : Matrix (Fin 2) (Fin 1) ℂ := of fun j _ ↦ if j = 0 then (rows i 0 0)⁻¹ else 0
  have h : rows i * R = 1 := by
    ext a b; fin_cases a; fin_cases b; fin_cases i <;>
      norm_num [R, rows, Matrix.mul_apply, Fin.sum_univ_two]
  have k := rank_mul_le_left (rows i) R; rw [h, rank_one, Fintype.card_fin] at k
  exact le_antisymm (rows i).rank_le_height k

private lemma trine_min : IsLeast {N : ℕ | AdmitsDimension trine N} 3 := by
  have h := isLeast_dilation_dimension trine trine_pos trine_sum
  simpa [trine_rank, Fin.sum_univ_succ] using h

example : AdmitsDimension trine 3 ∧ ¬AdmitsDimension trine 2 :=
  ⟨trine_min.1, fun h ↦ (by norm_num : ¬3 ≤ 2) (trine_min.2 h)⟩

private noncomputable def half : Qubit := (1 / 2 : ℂ) • 1
private noncomputable def padded : Fin 3 → Qubit := ![half, half, 0]

example : IsLeast {N : ℕ | AdmitsDimension padded N} 4 := by
  have pos : half.PosSemidef := PosSemidef.one.smul (by norm_num [Complex.le_def] : (0 : ℂ) ≤ 1 / 2)
  have rank : half.rank = 2 := by
    rw [half, rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (by norm_num)),
      rank_one, Fintype.card_fin]
  have h := isLeast_dilation_dimension padded (by
    intro i; fin_cases i <;> simp [padded, pos, PosSemidef.zero]) (by
    simp [padded, Fin.sum_univ_succ, half, ← add_smul]; norm_num)
  simpa [Fin.sum_univ_succ, padded, rank, rank_zero] using h

end Matrix.Naimark.Examples
