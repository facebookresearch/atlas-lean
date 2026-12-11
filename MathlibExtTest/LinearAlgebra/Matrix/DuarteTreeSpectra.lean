/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.DuarteTreeSpectra
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Matrix SimpleGraph Polynomial

-- Prescribe a claw, but delete a leaf rather than its center. The remaining three vertices
-- must still form a two-edge path. Its matrix is singular, although the full matrix is not.
example : ∃ A : Matrix (Fin 4) (Fin 4) ℝ, A.IsSymm ∧
    A 0 1 ≠ 0 ∧ A 0 2 ≠ 0 ∧ A 0 3 ≠ 0 ∧ A 1 2 = 0 ∧ A 1 3 = 0 ∧ A 2 3 = 0 ∧
    A.charpoly = (X + 3) * (X + 1) * (X - 2) * (X - 6) ∧
    (A.submatrix (fun i : {v : Fin 4 // v ≠ 3} ↦ i.val) Subtype.val).charpoly =
      (X + 2) * X * (X - 4) := by
  let l : Fin 4 → ℝ := ![-3, -1, 2, 6]
  let m : Fin 3 → ℝ := ![-2, 0, 4]
  obtain ⟨A, sym, graph, h, k⟩ := exists_isSymm_tree_interlacing_spectra
    (starGraph (0 : Fin 4)) (isTree_starGraph _) 3 (n := 3) rfl l m (by
      intro i; fin_cases i <;> norm_num [l, m, Fin.castSucc, Fin.succ, Matrix.cons_val_zero,
        Matrix.cons_val_succ])
  have edge (i : Fin 4) (hi : 0 ≠ i) := ((graph 0 i).mp (starGraph_center_adj hi)).2
  have nonedge (i j : Fin 4) (hi : i ≠ 0) (hj : j ≠ 0) (ij : i ≠ j) : A i j = 0 := by
    by_contra nz; have := (graph i j).mpr ⟨ij, nz⟩; simp [starGraph_adj, hi, hj] at this
  refine ⟨A, sym, edge 1 (by decide), edge 2 (by decide), edge 3 (by decide),
    nonedge 1 2 (by decide) (by decide) (by decide),
    nonedge 1 3 (by decide) (by decide) (by decide),
    nonedge 2 3 (by decide) (by decide) (by decide), ?_, ?_⟩
  · rw [h]; norm_num [Fin.prod_univ_succ, l, C_ofNat, mul_assoc]
  · rw [k]; norm_num [Fin.prod_univ_succ, m, C_ofNat, mul_assoc]
