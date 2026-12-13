/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.MaximalLoewnerContact
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Contact tests for two incomparable singular matrices

The strict and equality branches both occur. At an isotropic vector for the difference,
equality of the quadratic values does not guarantee contact. For one strict contact vector,
every common lower bound having that contact fails to be positive semidefinite.
-/

open scoped MatrixOrder
namespace Matrix.LoewnerContact.Examples
private abbrev F := Fin 3
private abbrev M := Matrix F F ℝ
private abbrev V := F → ℝ
private def A : M := diagonal ![1, 0, 2]
private def B : M := diagonal ![0, 1, 2]
private def x : V := ![1, 2, 0]
private def y : V := ![1, 1, 0]
private def z : V := ![0, 0, 1]
private def e : V := ![1, 0, 0]
private def realizes (v : V) := ∃ C : M, C.IsSymm ∧ C ≤ A ∧ C ≤ B ∧ C *ᵥ v = A *ᵥ v ∧
  ∀ D : M, C ≤ D → D ≤ A → D ≤ B → D = C
private lemma criterion (v : V) : realizes v ↔ v ⬝ᵥ A *ᵥ v < v ⬝ᵥ B *ᵥ v ∨ A *ᵥ v = B *ᵥ v :=
  exists_maximal_lower_bound_mulVec_eq_iff A B (isSymm_diagonal _) (isSymm_diagonal _) v

private lemma strict : realizes x := by
  apply (criterion x).2; left
  norm_num [A, B, x, dotProduct, Fin.sum_univ_succ, mulVec_diagonal]

-- The images on z coincide and are both nonzero.
example : realizes z ∧ (A *ᵥ z) 2 = 2 := by
  constructor
  · apply (criterion z).2; right; ext i; fin_cases i <;> norm_num [A, B, z, mulVec_diagonal]
  · norm_num [A, z, mulVec_diagonal]
private lemma isotropic : y ⬝ᵥ A *ᵥ y = y ⬝ᵥ B *ᵥ y := by
  norm_num [A, B, y, dotProduct, Fin.sum_univ_succ, mulVec_diagonal]
private lemma no_contact : ¬realizes y := by
  intro h; rcases (criterion y).mp h with lt | eq
  · exact lt.ne isotropic
  · have f := congrFun eq 0; norm_num [A, B, y, mulVec_diagonal] at f

private lemma not_pos {C : M} (cb : C ≤ B) (hx : C *ᵥ x = A *ᵥ x) : ¬C.PosSemidef := by
  intro h
  have he : B *ᵥ e = 0 := by ext i; fin_cases i <;> norm_num [B, e, mulVec_diagonal]
  have hi := (Matrix.le_iff.mp cb).dotProduct_mulVec_nonneg e
  rw [sub_mulVec, he, zero_sub, dotProduct_neg] at hi
  have ce : C *ᵥ e = 0 := h.dotProduct_mulVec_zero_iff.mp
    (by linarith [h.dotProduct_mulVec_nonneg e])
  have orth := h.isHermitian.star_dotProduct_mulVec_comm e x
  simp only [star_trivial, ce, hx, dotProduct_zero] at orth
  norm_num [A, e, x, mulVec_diagonal, dotProduct, Fin.sum_univ_succ] at orth

example : ∃ C : M, C ≤ A ∧ C ≤ B ∧ C *ᵥ x = A *ᵥ x ∧ ¬C.PosSemidef ∧
    ∀ D : M, C ≤ D → D ≤ A → D ≤ B → D = C := by
  obtain ⟨C, _, ca, cb, hx, hm⟩ := strict
  exact ⟨C, ca, cb, hx, not_pos cb hx, hm⟩

end Matrix.LoewnerContact.Examples
