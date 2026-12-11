/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.FoolingPositionRankBound
import MathlibExt.LinearAlgebra.Matrix.FoolingSetRank
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Examples for the fooling-position rank bound

Three positions of a rectangular rational matrix satisfy the cross-zero condition even though
its rank is only two. Conversely, the all-ones matrix shows why nonzero selected entries alone
do not suffice for the squared-rank bound.
-/

namespace Matrix.FoolingPositionExamples

/- A scaled three-cycle with permuted columns and an extra column. -/
private def cycle : Matrix (Fin 3) (Fin 4) ℚ := !![0, 2, 2, 2; 3, 0, 3, -3; -1, 1, 0, 2]

/- Pair rows `0, 1, 2` with columns `1, 2, 0`, respectively. -/
private def pairedCol : Fin 3 → Fin 4 := ![1, 2, 0]

private lemma selected_ne_zero : ∀ i, cycle i (pairedCol i) ≠ 0 := by decide

private lemma cross_eq_zero : ∀ i j, i ≠ j → cycle i (pairedCol j) * cycle j (pairedCol i) = 0 := by
  simp only [mul_eq_zero]
  decide

example : ∀ i, cycle i (pairedCol i) = ![(2 : ℚ), 3, -1] i := by decide

/- Factor through two coordinates for the upper bound; the leading minor has determinant `-6`. -/
private lemma rank_cycle : cycle.rank = 2 := by
  apply le_antisymm
  · let L : Matrix (Fin 3) (Fin 2) ℚ := !![2, 0; 0, 3; 1, -1]
    let R : Matrix (Fin 2) (Fin 4) ℚ := !![0, 1, 1, 1; 1, 0, 1, -1]
    have h : cycle = L * R := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [cycle, L, R, mul_apply, Fin.sum_univ_two]
    rw [h]
    exact (rank_mul_le_left L R).trans L.rank_le_width
  · let r : Fin 2 → Fin 3 := ![0, 1]
    let c : Fin 2 → Fin 4 := ![0, 1]
    have hd : (cycle.submatrix r c).det ≠ 0 := by
      rw [det_fin_two]
      change (0 : ℚ) * 0 - 2 * 3 ≠ 0
      norm_num
    simpa only [rank_of_det_ne_zero hd, Fintype.card_fin] using cycle.rank_submatrix_le r c

example : Fintype.card (Fin 3) ≤ cycle.rank ^ 2 := by rw [rank_cycle]; decide

example : cycle.rank < Fintype.card (Fin 3) := by rw [rank_cycle]; decide

/- The all-ones matrix has two nonzero diagonal entries but no cross-zero pair. -/
private def ones : Matrix (Fin 2) (Fin 2) ℚ := of fun _ _ => 1

private lemma rank_ones : ones.rank = 1 := by
  rw [rank_eq_finrank_span_cols]
  change Module.finrank ℚ (Submodule.span ℚ (Set.range fun _ : Fin 2 => (1 : Fin 2 → ℚ))) = 1
  rw [Set.range_const]
  exact finrank_span_singleton one_ne_zero

example : (∀ i, ones i i ≠ 0) ∧
    ¬ (∀ i j, i ≠ j → ones i j * ones j i = 0) ∧
    ¬ (Fintype.card (Fin 2) ≤ ones.rank ^ 2) := by
  rw [rank_ones]
  simp only [ones, of_apply, one_mul]
  decide

-- The theorem applies with different row and column types and a nonidentity pairing.
example : 3 ≤ cycle.rank ^ 2 :=
  cycle.card_le_rank_sq_of_fooling_positions id pairedCol selected_ne_zero cross_eq_zero

end Matrix.FoolingPositionExamples

-- The existing positive-characteristic construction has the same crossed-product convention.
-- Its 7 selected positions over the two-element field coexist with rank 3, not rank 7.
example : ∃ A : Matrix (Fin 7) (Fin 7) (ZMod 2), A.rank = 3 ∧
    (∀ i, A i i = 1) ∧ (∀ i j, i ≠ j → A i j * A j i = 0) ∧ 7 ≤ A.rank ^ 2 := by
  obtain ⟨A, hd, hc, hr⟩ := Matrix.exists_foolingSetMatrix_prime_power 2 1 (by decide)
  let B : Matrix (Fin 7) (Fin 7) (ZMod 2) := A
  have hdB (i : Fin 7) : B i i = 1 := hd i
  have hcB (i j : Fin 7) (h : i ≠ j) : B i j * B j i = 0 := hc i j h
  refine ⟨B, hr, hdB, hcB, ?_⟩
  exact B.card_le_rank_sq_of_fooling_positions (id : Fin 7 → Fin 7) id
    (fun i ↦ (hdB i).trans_ne one_ne_zero) hcB
