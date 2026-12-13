/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.CartesianGraphCPBlockUpdate
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Checks with an observed entry and a nontrivial graph on the updated axis. -/

open Matrix Finset CartesianGraphCPCompletion

private abbrev oneCol : Factor 1 1 := fun _ _ => 1
private abbrev current : Factor 2 1 := fun i _ => if i = 0 then 1 else 3
private noncomputable abbrev nextCol : Factor 2 1 := fun i _ => if i = 0 then 7 / 2 else 1
private abbrev mask : Finset (Vertex 2 1 1) := {(0,0,0)}
private abbrev dataV : Vertex 2 1 1 → ℝ := fun _ => 4

private lemma edge_degree (i : Fin 2) [Fintype ((⊤ : SimpleGraph (Fin 2)).neighborSet i)] :
    (⊤ : SimpleGraph (Fin 2)).degree i = 1 := by
  rw [← SimpleGraph.ncard_neighborSet]
  have h : (⊤ : SimpleGraph (Fin 2)).neighborSet i = {i.rev} := by
    ext j; fin_cases i <;> fin_cases j <;> decide
  simp [h]

-- At vertex 0 the half graph energy contributes 1 - 3; the observation contributes 1 - 4.
example : HasDerivAt (fun t : ℝ => objective ⊤ ⊥ ⊥ mask dataV 1
    (current + single 0 0 t) oneCol oneCol) (-5) 0 := by
  have h := (cp_block_derivative_and_update ⊤ ⊥ ⊥ mask dataV current oneCol oneCol 1).2.1 0 0
  convert h using 1
  norm_num [mask, dataV, current, oneCol, fit, Matrix.mul_apply, hadamard_apply,
    SimpleGraph.degMatrix, edge_degree, SimpleGraph.adjMatrix_apply,
    Matrix.one_apply, diagonal_apply, Fin.sum_univ_two]

-- Updating both entries at once gives (7/2, 1), including the unobserved second vertex.
example : objective ⊤ ⊥ ⊥ mask dataV 1 nextCol oneCol oneCol ≤
    objective ⊤ ⊥ ⊥ mask dataV 1 current oneCol oneCol := by
  have h := ((cp_block_derivative_and_update ⊤ ⊥ ⊥ mask dataV current oneCol oneCol 1).2.2
    (by norm_num) (fun _ _ => by norm_num [dataV])
    (fun i _ => by dsimp [current]; split <;> norm_num)
    (fun _ _ => by norm_num [oneCol]) (fun _ _ => by norm_num [oneCol])).2.2.2
  apply le_of_eq_of_le _ (h ?_)
  · congr 1; ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [mask, dataV, current, nextCol, oneCol, fit, Matrix.mul_apply, hadamard_apply,
        SimpleGraph.degMatrix, edge_degree, SimpleGraph.adjMatrix_apply,
        Matrix.one_apply, diagonal_apply, Fin.sum_univ_two]
  · intro i j; fin_cases i <;> fin_cases j <;>
      norm_num [mask, current, oneCol, fit, Matrix.mul_apply, hadamard_apply,
        SimpleGraph.degMatrix, edge_degree,  Matrix.one_apply, diagonal_apply,
        Fin.sum_univ_two]

-- A zero coefficient can be fixed even with strictly negative derivative: the other
-- component supplies the positive denominator. Fixedness does not imply dual feasibility.
private abbrev zeroFirst : Factor 1 2 := fun _ k => if k = 0 then 0 else 1
private abbrev both : Factor 1 2 := fun _ _ => 1

example : deriv (fun t : ℝ => objective ⊥ ⊥ ⊥ univ (fun _ => 3) 0
    (zeroFirst + single 0 0 t) both both) 0 = -2 := by
  have h := (cp_block_derivative_and_update ⊥ ⊥ ⊥ univ (fun _ => 3)
    zeroFirst both both 0).2.1 0 0
  convert h.deriv using 1
  have hzero (u : Vertex 1 1 1) : u.2.2 = 0 := Subsingleton.elim ..
  norm_num [zeroFirst, both, fit, hzero, Fintype.sum_prod_type, Fin.sum_univ_two]
