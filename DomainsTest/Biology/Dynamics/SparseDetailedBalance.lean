/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Dynamics.SparseDetailedBalance
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Sparse detailed balance: an even split and an indivisible load -/

namespace DomainsTest.Biology.Dynamics.SparseDetailedBalance

open Domains.Biology.Dynamics.BalancedRealizationLP Finset

example : ∃ (u v : Fin 2 → Fin 2 ⊕ Bool) (r : Fin 2 → ℝ), (∀ i, 0 ≤ r i) ∧
    pairCoefficients (supplyExponents 2) u v r = supplyDemand (fun _ => 3) := by
  apply (partition_iff_sparse_detailed (fun _ => 3) (by simp)).mp
  exact ⟨{0}, by norm_num [Fin.sum_univ_two]⟩

example : ¬∃ (u v : Fin 1 → Fin 1 ⊕ Bool) (r : Fin 1 → ℝ), (∀ i, 0 ≤ r i) ∧
    pairCoefficients (supplyExponents 1) u v r = supplyDemand (fun _ => 1) := by
  rw [← partition_iff_sparse_detailed _ (by simp)]
  rintro ⟨s, hs⟩
  simp at hs

-- The two active unordered pairs of a symmetric matrix are counted once, not four times.
-- Both the exact budget and a larger padded budget produce the same kinetic coefficients.
example : let Y : Fin 3 → ℕ := ![0, 1, 3]
    let K : Matrix (Fin 3) (Fin 3) ℝ := !![-2, 2, 0; 2, -3, 1; 0, 1, -1]
    (positivePairs Y K).card = 2 ∧ ∀ n ≥ 2,
      ∃ (u v : Fin n → Fin 3) (r : Fin n → ℝ), (∀ i, 0 ≤ r i) ∧
        pairCoefficients Y u v r = ![2, 0, -2] := by
  intro Y K
  have hp : positivePairs Y K = {(0, 1), (1, 2)} := by
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> norm_num [positivePairs, Y, K]
  have hc : (positivePairs Y K).card = 2 := by rw [hp]; decide
  refine ⟨hc, fun n hn => pairList_of_sparse_matrix (K := K) (Y := Y) ?_ ?_ ?_ (hc ▸ hn)⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> norm_num [Y] at *
  · refine ⟨?_, ?_, ?_⟩
    · ext s j
      fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_three, K, Y]
    · intro j
      fin_cases j <;> norm_num [K, Fin.sum_univ_three]
    · intro i j hij
      fin_cases i <;> fin_cases j <;> norm_num [K] at *
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl

-- The matrix predicate itself, not just the list predicate, rejects an odd total.
example : ¬HasSparseMatrix (supplyExponents 1) (supplyDemand (fun _ => 1)) 1 := by
  rw [← partition_iff_sparse_matrix _ (by simp)]
  rintro ⟨s, hs⟩
  simp at hs

end DomainsTest.Biology.Dynamics.SparseDetailedBalance
