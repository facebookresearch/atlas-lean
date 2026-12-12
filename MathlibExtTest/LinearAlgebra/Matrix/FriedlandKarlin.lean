/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.FriedlandKarlin
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Matrix Finset Polynomial

private noncomputable abbrev rad (A : Matrix (Fin 2) (Fin 2) ℝ) :=
  (spectralRadius ℂ (A.map (algebraMap ℝ ℂ))).toReal

private lemma rad_pair {A : Matrix (Fin 2) (Fin 2) ℝ} {a b : ℝ} (ha : 0 < a) (hb : |b| ≤ a)
    (ch : ∀ z : ℂ, ((A.map (algebraMap ℝ ℂ)).charpoly).eval z = (z - a) * (z - b)) :
    rad A = a := by
  let M := A.map (algebraMap ℝ ℂ)
  have mem (z : ℂ) : z ∈ spectrum ℂ M ↔ z = a ∨ z = b := by
    rw [mem_spectrum_iff_isRoot_charpoly, IsRoot.def, ch, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  suffices h : spectralRadius ℂ M = ENNReal.ofReal a by
    change (spectralRadius ℂ M).toReal = a; rw [h, ENNReal.toReal_ofReal ha.le]
  rw [spectralRadius_eq_of_unital]; apply le_antisymm
  · apply iSup₂_le; intro z hz
    have bound : ‖z‖ ≤ a := by rcases (mem z).mp hz with rfl | rfl <;> simp [abs_of_pos ha, hb]
    apply ENNReal.coe_le_coe.mpr; rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ ha.le]; exact bound
  · have h := le_iSup₂ (f := fun (z : ℂ) (_ : z ∈ spectrum ℂ M) ↦ (‖z‖₊ : ENNReal))
      (a : ℂ) ((mem _).mpr (Or.inl rfl))
    convert h using 1
    apply congrArg (fun x : NNReal ↦ (x : ENNReal)); apply NNReal.eq
    simp [Real.coe_toNNReal _ ha.le, abs_of_pos ha]

-- An irreducible two-cycle gives equality for a nonconstant diagonal, not just for cI.
example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    let d : Fin 2 → ℝ := ![1, 9]
    rad A * (∏ i, (d i) ^ (1 / 2 : ℝ)) ≤ rad (diagonal d * A) ∧
      rad A * (∏ i, (d i) ^ (1 / 2 : ℝ)) = rad (diagonal d * A) := by
  intro A d
  have ra : rad A = 1 := rad_pair (b := -1) (by norm_num) (by norm_num) (by
    intro z; rw [charpoly_fin_two]; norm_num [A, trace, det_fin_two, Fin.sum_univ_two]; ring)
  have rb : rad (diagonal d * A) = 3 := rad_pair (b := -3) (by norm_num) (by norm_num) (by
    intro z; rw [charpoly_fin_two]
    norm_num [A, d, trace, det_fin_two, Fin.sum_univ_two, diagonal_mul]; ring)
  have irr : A.IsIrreducible := (isIrreducible_iff_exists_pow_pos (by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [A])).mpr (by
      intro i j; fin_cases i <;> fin_cases j
      · exact ⟨2, by decide, by norm_num [A, pow_two, Matrix.mul_apply, Fin.sum_univ_two]⟩
      · exact ⟨1, by decide, by norm_num [A]⟩
      · exact ⟨1, by decide, by norm_num [A]⟩
      · exact ⟨2, by decide, by norm_num [A, pow_two, Matrix.mul_apply, Fin.sum_univ_two]⟩)
  let u : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let v : Fin 2 → ℝ := fun _ ↦ 1
  have left : u ᵥ* A = rad A • u := by
    rw [ra]; ext j; fin_cases j <;> norm_num [u, A, vecMul, dotProduct, Fin.sum_univ_two]
  have right : A *ᵥ v = rad A • v := by
    rw [ra]; ext i; fin_cases i <;> norm_num [v, A, mulVec, dotProduct, Fin.sum_univ_two]
  constructor
  · have h := irr.spectralRadius_diagonal_mul_ge_geomMean d u v
      (by intro i; fin_cases i <;> norm_num [d]) (by intro i; norm_num [u])
      (by intro i; exact zero_lt_one) (by norm_num [u, v, dotProduct, Fin.sum_univ_two]) left right
    simpa [u, v, rad] using h
  · rw [ra, rb, Fin.prod_univ_two]; norm_num [d, ← Real.sqrt_eq_rpow]; exact
      (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).mpr (by norm_num)

-- Nonuniform left/right coordinate products matter. At weights (1 / 4,3 / 4), scaling
-- the second row by sixteen gives lower bound eight, strictly below the radius 49 / 4.
example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 4, 3 / 4; 1 / 4, 3 / 4]
    let d : Fin 2 → ℝ := ![1, 16]
    rad A * (1 : ℝ) ^ (1 / 4 : ℝ) * (16 : ℝ) ^ (3 / 4 : ℝ) < rad (diagonal d * A) := by
  intro A d
  have ra : rad A = 1 := rad_pair (b := 0) (by norm_num) (by norm_num) (by
    intro z; rw [charpoly_fin_two]; norm_num [A, trace, det_fin_two, Fin.sum_univ_two]; ring)
  have rb : rad (diagonal d * A) = 49 / 4 := rad_pair (b := 0) (by norm_num) (by norm_num) (by
    intro z; rw [charpoly_fin_two]
    norm_num [A, d, trace, det_fin_two, Fin.sum_univ_two, diagonal_mul]; ring)
  have e : (16 : ℝ) ^ (3 / 4 : ℝ) = 8 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [ra, rb, e]; norm_num
