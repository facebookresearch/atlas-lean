/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.MatchingCofactorSupport
import Mathlib.Tactic

/-! # Masked cofactors on triangular and complete bipartite masks

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §2.1, Lemma 2.4, p. 14, and §2.1.1, Algorithm 2.7, p. 16. These
examples distinguish all-edge support from graph decision and are supplied here.
-/

open MatchingCofactorSupport Finset Matrix

private abbrev tri (i j : Fin 2) := i ≤ j

-- Upper triangular: the off-diagonal edge (0,1) is present but forbidden. The absent reverse
-- edge has a nonzero unmasked cofactor; forgetting the adjacency test would report it.
example : tri 0 1 ∧ ¬Allowed tri (0, 1) ∧
    ((!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ).adjugate 0 1 ≠ 0) := by
  refine ⟨by decide, ?_, by norm_num [Matrix.adjugate_fin_two]⟩
  rw [deletion]; decide +kernel

example : reported tri (fun _ => (1 : ℚ)) = {(0, 0), (1, 1)} := by
  have mat : (Matrix.of fun i j : Fin (1 + 1) => if tri i j then (1 : ℚ) else 0) =
      !![1, 1; 0, 1] := by ext i j; fin_cases i <;> fin_cases j <;> decide
  have adj : (Matrix.of fun i j : Fin (1 + 1) => if tri i j then (1 : ℚ) else 0).adjugate =
      !![1, -1; -(0 : ℚ), 1] := by rw [mat]; exact Matrix.adjugate_fin_two_of ..
  ext ⟨i,j⟩; simp only [reported, adj, mem_filter, mem_univ, true_and]
  fin_cases i <;> fin_cases j <;> norm_num [tri]

-- Even nonzero weights can be unlucky. On the full 3×3 graph all nine edges are allowed;
-- at all-one weights each 2×2 minor vanishes (two determinant terms cancel).
example : allowedSet (fun _ _ : Fin 3 => True) = univ ∧
    reported (fun _ _ : Fin 3 => True) (fun _ => (1 : ℚ)) = ∅ := by
  constructor
  · ext ⟨i,j⟩; simp only [allowedSet, mem_filter, mem_univ, true_and, iff_true]
    exact ⟨Equiv.swap i j, Equiv.swap_apply_right .., fun _ => trivial⟩
  · ext ⟨i,j⟩
    simp [reported, adjugate_fin_succ_eq_det_submatrix, det_fin_two]

-- A one-by-one graph has a degree-zero cofactor: a present edge is certified even at weight zero.
example : reported (fun _ _ : Fin 1 => True) (fun _ => (0 : ℚ)) = univ := by
  ext ⟨i,j⟩; fin_cases i; fin_cases j; simp [reported, Matrix.adjugate_fin_one]
