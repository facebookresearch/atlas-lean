/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.LevingerMonotonicity
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

open Matrix Polynomial Set

-- The reducible three-by-three example of Altenberg–Cohen, §2.1, (1), p. 3.
private noncomputable abbrev A : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 0, 0, 0; 0, 0, 2 / 5]

private noncomputable abbrev Z (t : ℝ) := (((1 - t) • A + t • Aᵀ).map (algebraMap ℝ ℂ))

private noncomputable abbrev f (t : ℝ) := (spectralRadius ℂ (Z t)).toReal

private lemma roots {z : ℂ} {t a : ℝ} (ha : a * a = t * (1 - t)) :
    z ∈ spectrum ℂ (Z t) ↔ z = (2 / 5 : ℂ) ∨ z = (a : ℂ) ∨ z = -(a : ℂ) := by
  rw [mem_spectrum_iff_isRoot_charpoly, IsRoot.def, eval_charpoly]
  have h : (a : ℂ) * a = (t : ℂ) * (1 - t) := by exact_mod_cast ha
  have eq : (scalar (Fin 3) z - Z t).det = (z - 2 / 5) * (z - a) * (z + a) := by
    rw [det_fin_three]
    have ent (i j : Fin 3) : Z t i j = (((1 - t) * A i j + t * A j i : ℝ) : ℂ) := rfl
    simp only [Matrix.sub_apply, scalar_apply, diagonal_apply, ent]
    norm_num [A]
    linear_combination (z - 2 / 5) * h
  rw [eq]; simp [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg, or_assoc]

private lemma radius {t a : ℝ} (ha : a * a = t * (1 - t)) (hpos : 0 ≤ a) :
    f t = max (2 / 5) a := by
  let r := max (2 / 5 : ℝ) a
  have hr : 0 ≤ r := le_trans (by norm_num : (0 : ℝ) ≤ 2 / 5) (le_max_left _ _)
  suffices e : spectralRadius ℂ (Z t) = ENNReal.ofReal r by
    change (spectralRadius ℂ (Z t)).toReal = r; rw [e, ENNReal.toReal_ofReal hr]
  rw [spectralRadius_eq_of_unital]; apply le_antisymm
  · apply iSup₂_le; intro z hz
    apply ENNReal.coe_le_coe.mpr; rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr]
    rcases (roots ha).mp hz with rfl | rfl | rfl
    · norm_num; exact le_max_left _ _
    · simp [r, abs_of_nonneg hpos]
    · simp [r, abs_of_nonneg hpos]
  · have mem : (r : ℂ) ∈ spectrum ℂ (Z t) := by
      apply (roots ha).mpr; rcases le_total a (2 / 5) with le | le
      · left; simp [r, max_eq_left le]
      · right; left; simp [r, max_eq_right le]
    have h := le_iSup₂ (f := fun (k : ℂ) (_ : k ∈ spectrum ℂ (Z t)) ↦ (‖k‖₊ : ENNReal))
      (r : ℂ) mem
    convert h using 1; apply congrArg (fun x : NNReal ↦ (x : ENNReal)); apply NNReal.eq
    simp [Real.coe_toNNReal _ hr, abs_of_nonneg hr]

-- The radius has a flat segment and then increases. At t=1 / 5 it is strictly below
-- the chord from t=0 to t=1 / 2: Levinger's monotonicity does not entail concavity.
example : MonotoneOn (fun t ↦ spectralRadius ℂ (Z t)) (Icc 0 (1 / 2 : ℝ)) ∧
    AntitoneOn (fun t ↦ spectralRadius ℂ (Z t)) (Icc (1 / 2 : ℝ) 1) ∧
    f (1 / 5) < (3 / 5) * f 0 + (2 / 5) * f (1 / 2) := by
  have nn (i j) : 0 ≤ A i j := by fin_cases i <;> fin_cases j <;> norm_num [A]
  have H := monotoneOn_antitoneOn_spectralRadius_transpose_mix A nn
  refine ⟨H.1, H.2, ?_⟩
  rw [radius (a := 2 / 5) (by norm_num) (by norm_num),
    radius (a := 0) (by norm_num) (by norm_num),
    radius (a := 1 / 2) (by norm_num) (by norm_num)]; norm_num
