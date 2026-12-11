/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.UniquePathSpectrum
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A signed tree and cancellation on a four-cycle -/

open SimpleGraph Matrix Polynomial Finset

namespace UniquePathSpectrumTest

private abbrev A : Matrix (Fin 3) (Fin 3) ℝ := !![3, -2, 1; -2, 4, 0; 1, 0, -1]

-- Two leaves at distance two force three distinct eigenvalues, without computing them.
example : A.charpoly.roots.toFinset.card = 3 := by
  let G := starGraph (0 : Fin 3)
  have sym : A.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [A]
  have graph (i j) : G.Adj i j ↔ i ≠ j ∧ A i j ≠ 0 := by
    rw [starGraph_adj]; fin_cases i <;> fin_cases j <;> norm_num [A]
  have tree : G.IsTree := isTree_starGraph _
  have far := tree.connected.one_lt_dist_of_ne_of_not_adj (by decide : (1 : Fin 3) ≠ 2)
    (by simp [G, starGraph_adj])
  have diam := G.dist_le_diam (u := 1) (v := 2) (G.connected_iff_ediam_ne_top.mp tree.connected)
  have bound := diam_add_one_le_card_eigenvalues_of_tree G tree A sym graph
  have upper := A.charpoly.roots.toFinset_card_le.trans A.charpoly.card_roots'
  rw [charpoly_natDegree_eq_dim, Fintype.card_fin] at upper; omega

-- Opposite vertices of this signed four-cycle have two shortest paths. Their products
-- are +1 and -1: the square entry vanishes and only two distinct roots are possible.
private abbrev B : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 1, 1; 0, 0, 1, -1; 1, 1, 0, 0; 1, -1, 0, 0]

example : (B ^ 2) 0 1 = 0 ∧ B.charpoly.roots.toFinset.card ≤ 2 := by
  constructor
  · norm_num [pow_two, Matrix.mul_apply, Fin.sum_univ_four, B]
  · have poly : B.charpoly = ((X ^ 2 - C (2 : ℝ)) ^ 2) := by
      rw [Matrix.charpoly, det_succ_row_zero, Fin.sum_univ_four]
      norm_num [det_fin_three, submatrix_apply, charmatrix_apply, diagonal, B,
        Fin.succAbove, Fin.succ, Fin.castSucc, Polynomial.C_ofNat]; ring
    rw [poly, roots_pow, two_nsmul, Multiset.toFinset_add, union_self]
    exact ((X ^ 2 - C (2 : ℝ)).roots.toFinset_card_le.trans (card_roots' _)).trans_eq
      (natDegree_X_pow_sub_C (n := 2) (2 : ℝ))

end UniquePathSpectrumTest
