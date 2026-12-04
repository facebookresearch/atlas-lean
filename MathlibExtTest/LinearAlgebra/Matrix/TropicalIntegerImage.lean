/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.TropicalIntegerImage
import Mathlib.Algebra.Tropical.BigOperators
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open MaxTropical
open scoped Matrix

private noncomputable def feasible : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 / 4, 3 / 2, 1 / 4; 1 / 4, 1 / 4, 3 / 2; 0, 0, 0]

private noncomputable def oneColumn : Matrix (Fin 3) (Fin 1) ℝ :=
  feasible.submatrix id (fun _ ↦ 0)

private theorem fract_eq_sub_of_le_lt {r : ℝ} {q : ℤ}
    (h₁ : (q : ℝ) ≤ r) (h₂ : r < (q : ℝ) + 1) : Int.fract r = r - (q : ℝ) := by
  rw [Int.fract, Int.floor_eq_iff.mpr ⟨h₁, h₂⟩]

private theorem fract_quarter : Int.fract (1 / 4 : ℝ) = 1 / 4 := by
  simpa using fract_eq_sub_of_le_lt (q := 0) (r := 1 / 4) (by norm_num) (by norm_num)

private theorem fract_three_halves : Int.fract (3 / 2 : ℝ) = 1 / 2 := by
  rw [fract_eq_sub_of_le_lt (q := 1) (r := 3 / 2) (by norm_num) (by norm_num)]
  norm_num

private theorem feasible_fract (i : Fin 2) (j : Fin 3) :
    Int.fract (feasible (Fin.castSucc i) j) ≠ 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [feasible, fract_quarter, fract_three_halves]

private theorem reducedProduct_eq_one (i : Fin 2) :
    (fun j : {j : Fin 3 // j ≠ 0} ↦ trop (feasible (Fin.castSucc i) j : WithBot ℝ)) ⬝ᵥ
      (fun _ ↦ trop ((-1 / 2 : ℝ) : WithBot ℝ)) = trop ((1 : ℝ) : WithBot ℝ) := by
  apply untrop_injective
  rw [untrop_trop, dotProduct, MaxTropical.Finset.untrop_sum']
  change Finset.univ.sup
    (fun j : {j : Fin 3 // j ≠ 0} ↦ ((feasible (Fin.castSucc i) j + (-1 / 2) : ℝ) : WithBot ℝ)) =
    ((1 : ℝ) : WithBot ℝ)
  apply le_antisymm
  · apply Finset.sup_le
    rintro ⟨j, hj⟩ _
    rw [WithBot.coe_le_coe]
    fin_cases i <;> fin_cases j <;> norm_num [feasible] at *
  · let j : {j : Fin 3 // j ≠ 0} := ⟨Fin.succ i, by simp⟩
    have h : feasible (Fin.castSucc i) j + (-1 / 2) = 1 := by
      fin_cases i <;> norm_num [feasible, j]
    have hj := Finset.le_sup
      (f := fun j : {j : Fin 3 // j ≠ 0} ↦ ((feasible (Fin.castSucc i) j + (-1 / 2) : ℝ) : WithBot ℝ))
      (Finset.mem_univ j)
    rwa [h] at hj

/-- The first column has equal nonzero fractional parts in both non-last rows. Removing it and
using two entries equal to `-1/2` yields an integer image. -/
private theorem feasible_has_integer_image :
    ∃ x : Fin 3 → ℝ, ∀ i, ∃ q : ℤ,
      (fun j ↦ trop (feasible i j : WithBot ℝ)) ⬝ᵥ (fun j ↦ trop (x j : WithBot ℝ)) =
        trop ((q : ℝ) : WithBot ℝ) := by
  apply (Matrix.exists_int_maxTropical_dotProduct_iff_of_lastRow_eq_zero (m := 2) feasible ?_ feasible_fract).2
  · refine ⟨0, fun _ ↦ -1 / 2, fun _ ↦ by norm_num, fun i ↦ ⟨1, ?_, ?_⟩⟩
    · simpa using reducedProduct_eq_one i
    · fin_cases i <;> norm_num [feasible]
  · intro j
    fin_cases j <;> norm_num [feasible]

/-- Deleting the sole column gives tropical zero, so there is no integer image. -/
private theorem oneColumn_has_no_integer_image :
    ¬ ∃ x : Fin 1 → ℝ, ∀ i, ∃ q : ℤ,
      (fun j ↦ trop (oneColumn i j : WithBot ℝ)) ⬝ᵥ (fun j ↦ trop (x j : WithBot ℝ)) =
        trop ((q : ℝ) : WithBot ℝ) := by
  have hlast (j : Fin 1) : oneColumn 2 j = 0 := by
    fin_cases j
    rfl
  have hfract (i : Fin 2) (j : Fin 1) : Int.fract (oneColumn (Fin.castSucc i) j) ≠ 0 := by
    fin_cases j
    simpa [oneColumn] using feasible_fract i 0
  intro hx
  obtain ⟨k, z, _, h⟩ :=
    (Matrix.exists_int_maxTropical_dotProduct_iff_of_lastRow_eq_zero (m := 2) oneColumn hlast hfract).1 hx
  obtain ⟨q, hq, _⟩ := h 0
  have : IsEmpty {j : Fin 1 // j ≠ k} :=
    ⟨fun j ↦ j.property (Subsingleton.elim j.1 k)⟩
  have hbot : (⊥ : WithBot ℝ) = ((q : ℝ) : WithBot ℝ) := by
    simpa [dotProduct] using congrArg untrop hq
  exact WithBot.bot_ne_coe hbot

private noncomputable def twoRows : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 / 4, 3 / 2; 0, 0]

/-- The input `(0, -1/2)` gives the integer image `(1, 0)` of a two-row matrix. The forward
implication produces a reduced certificate containing an integer output and its lower bound. -/
private theorem twoRows_has_reduced_certificate :
    ∃ (k : Fin 2) (z : {j : Fin 2 // j ≠ k} → ℝ), (∀ j, z j ≤ 0) ∧
      ∃ q : ℤ, (fun j : {j : Fin 2 // j ≠ k} ↦ trop (twoRows 0 j : WithBot ℝ)) ⬝ᵥ
        (fun j ↦ trop (z j : WithBot ℝ)) = trop ((q : ℝ) : WithBot ℝ) ∧ twoRows 0 k ≤ (q : ℝ) := by
  have hlast (j : Fin 2) : twoRows (Fin.last 1) j = 0 := by
    fin_cases j <;> rfl
  have hfract (i : Fin 1) (j : Fin 2) : Int.fract (twoRows (Fin.castSucc i) j) ≠ 0 := by
    fin_cases i
    fin_cases j <;> norm_num [twoRows, fract_quarter, fract_three_halves]
  let x : Fin 2 → ℝ := ![0, -1 / 2]
  have hx (i : Fin 2) : ∃ q : ℤ,
      (fun j ↦ trop (twoRows i j : WithBot ℝ)) ⬝ᵥ (fun j ↦ trop (x j : WithBot ℝ)) =
        trop ((q : ℝ) : WithBot ℝ) := by
    refine ⟨![1, 0] i, untrop_injective ?_⟩
    rw [untrop_trop, dotProduct, Fin.sum_univ_two, MaxTropical.untrop_add]
    change max ((twoRows i 0 + x 0 : ℝ) : WithBot ℝ) ((twoRows i 1 + x 1 : ℝ) : WithBot ℝ) = _
    rw [← WithBot.coe_max, WithBot.coe_eq_coe]
    fin_cases i <;> norm_num [twoRows, x, max_def]
  obtain ⟨k, z, hz, hrows⟩ :=
    (Matrix.exists_int_maxTropical_dotProduct_iff_of_lastRow_eq_zero (m := 1) twoRows hlast hfract).1 ⟨x, hx⟩
  exact ⟨k, z, hz, hrows 0⟩

/-- A matrix with no columns has no integer image, including when it has only one row. -/
private theorem zeroColumns_has_no_integer_image (A : Matrix (Fin 1) (Fin 0) ℝ) :
    ¬ ∃ x : Fin 0 → ℝ, ∀ i, ∃ q : ℤ,
      (fun j ↦ trop (A i j : WithBot ℝ)) ⬝ᵥ (fun j ↦ trop (x j : WithBot ℝ)) =
        trop ((q : ℝ) : WithBot ℝ) := by
  intro hx
  obtain ⟨k, -⟩ :=
    (Matrix.exists_int_maxTropical_dotProduct_iff_of_lastRow_eq_zero (m := 0) A
      (fun j ↦ j.elim0) (fun i ↦ i.elim0)).1 hx
  exact k.elim0
