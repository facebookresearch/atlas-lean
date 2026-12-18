/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.GhouilaHouri
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-! # Examples of the equicoloring criterion -/

open Matrix Finset

-- This rectangular matrix has three nonzeros per column. Color any subset of the four
-- columns; the criterion balances all three rows with the same signs.
example (K : Finset (Fin 4)) : ∃ t : K → ℤ,
    (∀ j, t j ∈ ({-1, 1} : Set ℤ)) ∧
      ∀ i : Fin 3, (∑ j : K, (!![1, 1, 1, 1; 1, 1, 1, 1; 1, 1, 1, 1] :
        Matrix (Fin 3) (Fin 4) ℤ) i j * t j) ∈ ({-1, 0, 1} : Set ℤ) := by
  let U : Matrix (Fin 1) (Fin 1) ℤ := 1
  have unit : U.IsTotallyUnimodular := by
    intro k f g hf _
    have hk := Fintype.card_le_of_injective f hf
    simp only [Fintype.card_fin] at hk
    interval_cases k
    · exact ⟨1, by simp⟩
    · exact ⟨1, by simp [U, Matrix.one_apply, Subsingleton.elim (f 0) (g 0)]⟩
  let A := (!![1, 1, 1, 1; 1, 1, 1, 1; 1, 1, 1, 1] : Matrix (Fin 3) (Fin 4) ℤ)
  have eqn : A = U.submatrix (fun _ => 0) (fun _ => 0) := by decide
  apply ((Matrix.isTotallyUnimodular_iff_equicoloring 3 4 A).2.mp _) K
  rw [eqn]; exact unit.submatrix _ _

-- The odd cycle incidence matrix has determinant two. Although all entries are 0 or 1,
-- both the row and column criteria fail.
example :
    let A : Matrix (Fin 3) (Fin 3) ℤ := !![1, 1, 0; 0, 1, 1; 1, 0, 1]
    ¬ (∀ R : Finset (Fin 3), ∃ s : R → ℤ, (∀ i, s i ∈ ({-1, 1} : Set ℤ)) ∧
      ∀ j, (∑ i : R, s i * A i j) ∈ ({-1, 0, 1} : Set ℤ)) ∧
    ¬ (∀ K : Finset (Fin 3), ∃ t : K → ℤ, (∀ j, t j ∈ ({-1, 1} : Set ℤ)) ∧
      ∀ i, (∑ j : K, A i j * t j) ∈ ({-1, 0, 1} : Set ℤ)) := by
  intro A
  have bad : ¬ A.IsTotallyUnimodular := by
    intro h
    obtain ⟨s, hs⟩ := h 3 id id Function.injective_id Function.injective_id
    rw [submatrix_id_id, show A.det = 2 by norm_num [A, Matrix.det_fin_three]] at hs
    cases s <;> norm_num at hs
  obtain ⟨r, c⟩ := Matrix.isTotallyUnimodular_iff_equicoloring 3 3 A
  exact ⟨bad ∘ r.mpr, bad ∘ c.mpr⟩

example (A : Matrix (Fin 0) (Fin 2) ℤ) :
    ∀ R : Finset (Fin 0), ∃ s : R → ℤ, (∀ i, s i ∈ ({-1, 1} : Set ℤ)) ∧
      ∀ j, (∑ i : R, s i * A i j) ∈ ({-1, 0, 1} : Set ℤ) :=
  (Matrix.isTotallyUnimodular_iff_equicoloring 0 2 A).1.mp (by simp)
