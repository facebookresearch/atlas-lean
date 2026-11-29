/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Matrix.TutteMatrix
import Mathlib.Tactic.FinCases

/-!
# Tutte matrix tests

Compute the entries of the one-edge graph on two vertices and its determinant and total degree
from the two-by-two determinant formula. Also check that distinct edges use distinct variables,
an isolated vertex has a zero row, and the empty determinant is one.
-/

open Cslib.Algorithms.Lean.Matrix

private abbrev K₂ : SimpleGraph (Fin 2) := ⊤

private noncomputable abbrev x01 : MvPolynomial {p : Fin 2 × Fin 2 // p.1 < p.2} ℤ :=
  MvPolynomial.X ⟨(0, 1), by decide⟩

private theorem entry00 : tutteMatrix ℤ K₂ 0 0 = 0 :=
  tutteMatrix_apply_of_not_adj ℤ K₂.irrefl

private theorem entry01 : tutteMatrix ℤ K₂ 0 1 = x01 :=
  tutteMatrix_apply_of_adj_of_lt ℤ ((SimpleGraph.top_adj 0 1).2 (by decide)) (by decide)

private theorem entry10 : tutteMatrix ℤ K₂ 1 0 = -x01 :=
  tutteMatrix_apply_of_adj_of_gt ℤ ((SimpleGraph.top_adj 1 0).2 (by decide)) (by decide)

private theorem entry11 : tutteMatrix ℤ K₂ 1 1 = 0 :=
  tutteMatrix_apply_of_not_adj ℤ K₂.irrefl

example : (tutteMatrix ℤ K₂).transpose = -tutteMatrix ℤ K₂ := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.transpose_apply, Matrix.neg_apply, entry00, entry01, entry10, entry11]

private theorem det_two : (tutteMatrix ℤ K₂).det = x01 ^ 2 := by
  rw [Matrix.det_fin_two, entry00, entry01, entry10, entry11]
  simp [pow_two]

example : (tutteMatrix ℤ K₂).det.totalDegree = 2 := by
  rw [det_two]
  exact MvPolynomial.totalDegree_X_pow _ _

example : tutteMatrix ℤ (⊤ : SimpleGraph (Fin 3)) 0 1 ≠
    tutteMatrix ℤ (⊤ : SimpleGraph (Fin 3)) 0 2 := by
  rw [tutteMatrix_apply_of_adj_of_lt ℤ ((SimpleGraph.top_adj 0 1).2 (by decide)) (by decide),
    tutteMatrix_apply_of_adj_of_lt ℤ ((SimpleGraph.top_adj 0 2).2 (by decide)) (by decide)]
  intro h
  exact (by decide : (1 : Fin 3) ≠ 2) (congrArg (fun p ↦ p.val.2) (MvPolynomial.X_injective h))

private def singleEdge : SimpleGraph (Fin 3) :=
  SimpleGraph.fromRel fun i j ↦ i = 0 ∧ j = 1

private theorem isolatedRow (j : Fin 3) : tutteMatrix ℤ singleEdge 2 j = 0 := by
  apply tutteMatrix_apply_of_not_adj
  simp [singleEdge, SimpleGraph.fromRel_adj, show (2 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 1 by decide]

example : (tutteMatrix ℤ singleEdge).det = 0 := Matrix.det_eq_zero_of_row_eq_zero 2 isolatedRow

example : (tutteMatrix ℤ (⊥ : SimpleGraph (Fin 0))).det = 1 := Matrix.det_isEmpty

example : (tutteMatrix ℤ (⊥ : SimpleGraph (Fin 0))).det.totalDegree = 0 := by
  rw [Matrix.det_isEmpty, MvPolynomial.totalDegree_one]

-- Public API client, separate from the calculation giving the exact degree above.
example : (tutteMatrix ℤ K₂).det.totalDegree ≤ 2 := tutteMatrix_det_totalDegree_le ℤ K₂
