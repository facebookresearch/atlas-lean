/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.VariationDiminishing
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-! # Sign variation with zero coordinates and the strict positivity hypothesis -/

open Matrix Finset

namespace VariationTests

private def A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 2]

private lemma posA : MetaMathlibExt.Matrix.HasPositiveMinors A := by
  intro k r c hr hc
  have hk : k ≤ 2 := by simpa using Fintype.card_le_of_injective r hr.injective
  interval_cases k
  · simp
  · rw [Matrix.det_fin_one]
    change 0 < A (r 0) (c 0)
    generalize r 0 = a
    generalize c 0 = b
    fin_cases a <;> fin_cases b <;> norm_num [A]
  · have fix (f : Fin 2 → Fin 2) (hf : StrictMono f) : f = id := by
      have h := hf (show (0 : Fin 2) < 1 by decide)
      have h0 : f 0 = 0 := Fin.ext (by change (f 0).val < (f 1).val at h; omega)
      have h1 : f 1 = 1 := Fin.ext (by change (f 0).val < (f 1).val at h; omega)
      funext i
      fin_cases i
      · exact h0
      · exact h1
    rw [fix r hr, fix c hc, Matrix.submatrix_id_id]
    norm_num [A, Matrix.det_fin_two]

private lemma lower_opposite (a b : ℝ) (ha : a < 0) (hb : 0 < b) :
    Matrix.lowerSignVariations ![a, b] = 1 := by
  change List.signVariations [a, b] = 1
  rw [List.signVariations_cons_cons_of_ne_zero [] ha.ne hb.ne']
  simp [ha, hb]

private lemma lower_positive (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Matrix.lowerSignVariations ![a, b] = 0 := by
  change List.signVariations [a, b] = 0
  rw [List.signVariations_cons_cons_of_ne_zero [] ha.ne' hb.ne']
  simp [ha, hb]

private lemma image_zero : A *ᵥ ![-1, 1] = ![0, 1] := by
  funext i
  fin_cases i <;> norm_num [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma image_positive : A *ᵥ ![-2, 3] = ![1, 4] := by
  funext i
  fin_cases i <;> norm_num [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma upper_positive (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Matrix.upperSignVariations ![a, b] = 0 := by
  apply le_antisymm _ (Nat.zero_le _)
  apply Finset.sup_le
  intro σ _
  have he : (fun i : Fin 2 ↦ if ![a, b] i = 0 then (if σ i then (1 : ℝ) else -1) else ![a, b] i) =
      ![a, b] := by
    funext i
    fin_cases i <;> simp [ha.ne', hb.ne']
  change Matrix.lowerSignVariations _ ≤ 0
  rw [he, lower_positive a b ha hb]

private lemma one_le_upper_zero : 1 ≤ Matrix.upperSignVariations (![0, 1] : Fin 2 → ℝ) := by
  let σ : Fin 2 → Bool := fun _ ↦ false
  let y := (![0, 1] : Fin 2 → ℝ)
  let z := fun i ↦ if y i = 0 then (if σ i then (1 : ℝ) else -1) else y i
  have h : z = ![-1, 1] := by funext i; fin_cases i <;> norm_num [z, y, σ]
  have hh : 1 = Matrix.lowerSignVariations z := by
    rw [h, lower_opposite _ _ (by norm_num) (by norm_num)]
  exact hh.trans_le (Finset.le_sup (f := fun b : Fin 2 → Bool ↦ Matrix.lowerSignVariations
    (fun i ↦ if y i = 0 then (if b i then 1 else -1) else y i)) (Finset.mem_univ σ))

-- The zero in the output must be allowed to take the opposite sign.
example : Matrix.upperSignVariations (A *ᵥ ![-1, 1]) = 1 := by
  have hx : (![-1, 1] : Fin 2 → ℝ) ≠ 0 := by
    intro h; have := congrFun h 1; norm_num at this
  apply le_antisymm
  · exact (posA.variation_diminishing _ hx).trans_eq
      (lower_opposite _ _ (by norm_num) (by norm_num))
  · rw [image_zero]; exact one_le_upper_zero

-- Strict decrease is possible even though the input has both signs.
example : Matrix.upperSignVariations (A *ᵥ ![-2, 3]) < Matrix.lowerSignVariations ![-2, 3] := by
  rw [image_positive, upper_positive _ _ (by norm_num) (by norm_num),
    lower_opposite _ _ (by norm_num) (by norm_num)]
  decide

-- Strict total positivity cannot be replaced just by nonnegative minors: the identity leaves
-- a leading zero untouched, so the upper count exceeds the lower count.
example : Matrix.lowerSignVariations (![0, 1] : Fin 2 → ℝ) <
    Matrix.upperSignVariations ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![0, 1]) := by
  rw [Matrix.one_mulVec]
  have h : Matrix.lowerSignVariations (![0, 1] : Fin 2 → ℝ) = 0 := by
    change List.signVariations [0, (1 : ℝ)] = 0
    simp
  rw [h]
  exact one_le_upper_zero

-- The nonzero-input hypothesis matters even for our strictly totally positive matrix.
example : Matrix.lowerSignVariations (0 : Fin 2 → ℝ) < Matrix.upperSignVariations (A *ᵥ 0) := by
  rw [Matrix.mulVec_zero]
  let σ : Fin 2 → Bool := ![false, true]
  let z := fun i : Fin 2 ↦ if (0 : Fin 2 → ℝ) i = 0 then (if σ i then (1 : ℝ) else -1) else 0
  have h : z = ![-1, 1] := by funext i; fin_cases i <;> norm_num [z, σ]
  have hz : Matrix.lowerSignVariations z = 1 := by
    rw [h, lower_opposite _ _ (by norm_num) (by norm_num)]
  have hlow : Matrix.lowerSignVariations (0 : Fin 2 → ℝ) = 0 := by
    change List.signVariations [0, (0 : ℝ)] = 0
    simp
  rw [hlow]
  exact hz.symm.trans_le (Finset.le_sup (f := fun b : Fin 2 → Bool ↦ Matrix.lowerSignVariations
    (fun i ↦ if (0 : Fin 2 → ℝ) i = 0 then (if b i then 1 else -1) else (0 : Fin 2 → ℝ) i))
    (Finset.mem_univ σ))

end VariationTests
