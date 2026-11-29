/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Privacy.MatrixSensitivity
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests of ℓ₁ query matrix sensitivity

Compute the two column norms and all kinds of adjacent changes for a signed matrix. Also check
an empty query vector and use the sensitivity theorem as a client on the signed matrix.
-/

open Cslib.Crypto.Privacy
open scoped Matrix

local notation "Q₂" => (!![-2, 3; 1, -4] : Matrix (Fin 2) (Fin 2) ℝ)
local notation "colNorm₂" => (fun j : Fin 2 ↦ ‖WithLp.toLp 1 (Matrix.col Q₂ j)‖)
local notation "answer₂" => (fun x : Fin 2 → ℕ ↦ Q₂ *ᵥ (fun j ↦ (x j : ℝ)))
local notation "change₂" => (fun x y : Fin 2 → ℕ ↦ ‖WithLp.toLp 1 (answer₂ x - answer₂ y)‖)

private theorem column_zero : colNorm₂ 0 = 3 := by
  norm_num [PiLp.norm_eq_of_L1, Fin.sum_univ_two, Matrix.col, Real.norm_eq_abs]

private theorem column_one : colNorm₂ 1 = 7 := by
  norm_num [PiLp.norm_eq_of_L1, Fin.sum_univ_two, Matrix.col, Real.norm_eq_abs]

private theorem largest_column : Finset.univ.sup' Finset.univ_nonempty colNorm₂ = 7 := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun j _ ↦ ?_
    fin_cases j
    · exact column_zero.le.trans (by norm_num)
    · exact column_one.le
  · simpa only [column_one] using Finset.le_sup' colNorm₂ (Finset.mem_univ (1 : Fin 2))

-- Expanding the two dot products cancels the base counts. These values are independent of
-- the sensitivity theorem and hold no matter how many other records the histograms contain.
private theorem changes_for_increment (x : Fin 2 → ℕ) :
    change₂ (x + Pi.single 0 1) x = 3 ∧ change₂ (x + Pi.single 1 1) x = 7 := by
  constructor <;>
    norm_num [PiLp.norm_eq_of_L1, Real.norm_eq_abs, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Pi.single_apply] <;>
    ring_nf <;> norm_num

-- Verify the upper bound, including equal histograms and removal as well as addition,
-- using the explicit arithmetic for this matrix rather than the theorem under test.
example (x y : Fin 2 → ℕ) (h : histogramAdj x y) : change₂ x y ≤ 7 := by
  have hrev : change₂ x y = change₂ y x := by
    simp only [WithLp.toLp_sub]
    exact norm_sub_rev _ _
  rcases histogramAdj_iff_eq_or_add_single.mp h with rfl | ⟨j, rfl | rfl⟩
  · norm_num
  · fin_cases j
    · exact (changes_for_increment y).1.le.trans (by norm_num)
    · exact (changes_for_increment y).2.le
  · rw [hrev]
    fin_cases j
    · exact (changes_for_increment x).1.le.trans (by norm_num)
    · exact (changes_for_increment x).2.le

-- Both orders of a distinct maximizing pair attain 7.
example : ∃ x y : Fin 2 → ℕ, x ≠ y ∧ histogramAdj x y ∧ histogramAdj y x ∧
    change₂ x y = 7 ∧ change₂ y x = 7 := by
  let y : Fin 2 → ℕ := 0
  let x := y + Pi.single 1 1
  refine ⟨x, y, ?_, histogramAdj_iff_eq_or_add_single.mpr (Or.inr ⟨1, Or.inl rfl⟩),
    histogramAdj_iff_eq_or_add_single.mpr (Or.inr ⟨1, Or.inr rfl⟩),
    (changes_for_increment y).2, ?_⟩
  · intro h
    simpa [x, y] using congrFun h (1 : Fin 2)
  · simp only [WithLp.toLp_sub]
    rw [norm_sub_rev]
    simpa only [WithLp.toLp_sub] using (changes_for_increment y).2

-- Moving a record from one bin to another changes two counts and is not adjacency.
example : ¬ histogramAdj (![1, 0] : Fin 2 → ℕ) ![0, 1] := by
  intro h
  rcases histogramAdj_iff_eq_or_add_single.mp h with heq | ⟨j, hx | hy⟩
  · have hz := congrFun heq (0 : Fin 2)
    norm_num at hz
  · have hz := congrFun hx (1 : Fin 2)
    fin_cases j <;> norm_num [Pi.single_apply] at hz
  · have hz := congrFun hy (0 : Fin 2)
    fin_cases j <;> norm_num [Pi.single_apply] at hz

-- Empty columns and query differences have norm zero, even for a distinct neighbouring pair.
example (Q : Matrix (Fin 0) (Fin 1) ℝ) :
    (∀ j, ‖WithLp.toLp 1 (Q.col j)‖ = 0) ∧
    (∀ x y : Fin 1 → ℕ,
      ‖WithLp.toLp 1 (Q *ᵥ (fun j ↦ (x j : ℝ)) - Q *ᵥ (fun j ↦ (y j : ℝ)))‖ = 0) ∧
    ∃ x y : Fin 1 → ℕ, x ≠ y ∧ histogramAdj x y := by
  refine ⟨fun j ↦ by simp [PiLp.norm_eq_of_L1], fun x y ↦ by simp [PiLp.norm_eq_of_L1],
    (0 : Fin 1 → ℕ) + Pi.single 0 1, 0,
    ?_, histogramAdj_iff_eq_or_add_single.mpr (Or.inr ⟨0, Or.inl rfl⟩)⟩
  intro h
  simpa using congrFun h (0 : Fin 1)

-- A zero-row client gets the distinct witnesses from the theorem, not from a fixture.
example (Q : Matrix (Fin 0) (Fin 1) ℝ) :
    ∃ x y : Fin 1 → ℕ, histogramAdj x y ∧ x ≠ y ∧
      ‖WithLp.toLp 1 (Q *ᵥ (fun j ↦ (x j : ℝ)) - Q *ᵥ (fun j ↦ (y j : ℝ)))‖ = 0 := by
  obtain ⟨x, y, hxy, hne, hattains⟩ := (query_matrix_l1_sensitivity Q (by decide)).2
  have hmax : (Finset.univ : Finset (Fin 1)).sup' Finset.univ_nonempty
      (fun j ↦ ‖WithLp.toLp 1 (Q.col j)‖) = 0 :=
    Finset.sup'_eq_of_forall _ _ fun _ _ ↦ by simp [PiLp.norm_eq_of_L1]
  exact ⟨x, y, hxy, hne, hattains.symm.trans hmax⟩

-- A client uses `IsGreatest` to bound the change in answers by the computed column maximum.
example (x y : Fin 2 → ℕ) (h : histogramAdj x y) : change₂ x y ≤ 7 := by
  have hle := (query_matrix_l1_sensitivity Q₂ (by decide)).1.2
    (show change₂ x y ∈ {d : ℝ | ∃ u v : Fin 2 → ℕ, histogramAdj u v ∧ d = change₂ u v}
      from ⟨x, y, h, rfl⟩)
  exact hle.trans largest_column.le
