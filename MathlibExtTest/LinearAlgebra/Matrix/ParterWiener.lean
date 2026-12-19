/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.ParterWiener
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The center is forced in a signed, weighted star with a nonzero repeated eigenvalue -/

open Matrix SimpleGraph Polynomial

namespace ParterWienerTest

private abbrev A : Matrix (Fin 4) (Fin 4) ℝ := !![3, 1, -2, 2; 1, 2, 0, 0; -2, 0, 2, 0; 2, 0, 0, 2]
private abbrev G := starGraph (0 : Fin 4)

private lemma twice : A.charpoly.rootMultiplicity 2 = 2 := by
  let q : ℝ[X] := (X - 3) * (X - 2) - 9
  have charpoly : A.charpoly = q * (X - C (2 : ℝ)) ^ 2 := by
    rw [Matrix.charpoly, det_succ_row_zero, Fin.sum_univ_four]
    norm_num [q, det_fin_three, submatrix_apply, charmatrix_apply, diagonal, A,
      Fin.succAbove, Fin.succ, Fin.castSucc, Polynomial.C_ofNat]; ring
  have nr : ¬q.IsRoot 2 := by norm_num [q, IsRoot.def]
  have nz : q ≠ 0 := by intro h; apply nr; simp [h]
  rw [charpoly, rootMultiplicity_mul_X_sub_C_pow nz, rootMultiplicity_eq_zero nr, zero_add]

example : (A.submatrix (Subtype.val : {j : Fin 4 // j ≠ 0} → Fin 4)
    (Subtype.val : {j : Fin 4 // j ≠ 0} → Fin 4)).charpoly.rootMultiplicity 2 = 3 := by
  classical
  have sym : A.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [A]
  have graph (i j) : G.Adj i j ↔ i ≠ j ∧ A i j ≠ 0 := by
    rw [starGraph_adj]; fin_cases i <;> fin_cases j <;> norm_num [A]
  obtain ⟨v, dim, X, Y, Z, ne, _⟩ := exists_delete_multiplicity_eq_add_one_three_branches
    G (isTree_starGraph _) A sym graph 2 twice.ge
  have center : v = 0 := by
    by_contra hv
    let zero : {i : Fin 4 // i ≠ v} := ⟨0, Ne.symm hv⟩
    have conn : (G.induce {i | i ≠ v}).Connected := by
      apply Connected.of_isUniversal (v := zero)
      intro w hw; change (starGraph (0 : Fin 4)).Adj 0 w.val
      exact starGraph_center_adj (fun e ↦ hw (Subtype.ext e))
    exact ne (conn.preconnected.subsingleton_connectedComponent.elim X Y)
  subst v; simpa [twice] using dim

end ParterWienerTest
