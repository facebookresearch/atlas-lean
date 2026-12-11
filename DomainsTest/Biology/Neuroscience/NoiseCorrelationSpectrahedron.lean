/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.NoiseCorrelationSpectrahedron
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! # Fixed-variance populations in one, two and three dimensions -/

@[expose] public section

open Matrix PopulationCode Set

-- With one unit-variance neuron the entire spectrahedron has determinant one.
example {A : Matrix (Fin 1) (Fin 1) ℝ} (h : A ∈ noiseCovariances (fun _ => 1)) : A.det = 1 := by
  exact (det_fin_one A).trans (congrFun h.2 0)

private def pair (r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, r; r, 1]

-- The one-neuron floor need not be saturated: its region is the singleton unit covariance.
example : let S := noiseCovariancesWithFloor (fun _ : Fin 1 => 1) (1 / 2)
    (1 : Matrix (Fin 1) (Fin 1) ℝ) ∈ S.extremePoints ℝ ∧
      ((1 : Matrix (Fin 1) (Fin 1) ℝ) - (1 / 2 : ℝ) • 1).det = 1 / 2 := by
  dsimp only
  have hshift : (1 : Matrix (Fin 1) (Fin 1) ℝ) - (1 / 2 : ℝ) • 1 = (1 / 2 : ℝ) • 1 := by module
  have heq : noiseCovariancesWithFloor (fun _ : Fin 1 => 1) (1 / 2) = {1} := by
    ext A
    constructor
    · intro h
      apply Set.mem_singleton_iff.mpr
      ext i j
      fin_cases i
      fin_cases j
      simpa using congrFun h.1 0
    · rintro rfl
      refine ⟨by funext i; exact Matrix.one_apply_eq i, ?_⟩
      rw [hshift]
      exact Matrix.PosSemidef.one.smul (show 0 ≤ (1 / 2 : ℝ) by norm_num)
  rw [heq, extremePoints_singleton, hshift, det_fin_one]
  norm_num

private lemma pair_posDef {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) : (pair r).PosDef := by
  apply posDef_iff_dotProduct_mulVec.mpr
  constructor
  · apply Matrix.IsHermitian.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [pair]
  · intro x hx
    have hdet : 0 < 1 - r ^ 2 := by nlinarith [mul_pos (sub_pos.mpr hr.2) (sub_pos.mpr hr.1)]
    have hsum : 0 < (x 0 + r * x 1) ^ 2 + (1 - r ^ 2) * (x 1) ^ 2 := by
      by_cases h : x 1 = 0
      · have h0 : x 0 ≠ 0 := fun hz => hx (by funext i; fin_cases i <;> assumption)
        simpa [h] using sq_pos_of_ne_zero h0
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hdet (sq_pos_of_ne_zero h))
    simp [pair, mulVec, dotProduct, Fin.sum_univ_two, star_trivial]
    nlinarith only [hsum]

private theorem pair_information {r : ℝ} (hr₁ : r ≠ 1) (hr₂ : r ≠ -1) :
    linearFisherInformation ![1, 1] (pair r) = 2 / (1 + r) := by
  have hn : 1 - r * r ≠ 0 := by
    intro he
    have h : (r - 1) * (r + 1) = 0 := by linarith only [he]
    rcases mul_eq_zero.mp h with h | h
    · exact hr₁ (by linarith)
    · exact hr₂ (by linarith)
  have hp : 1 + r ≠ 0 := by intro h; apply hr₂; linarith
  simp [linearFisherInformation, pair, Matrix.inv_def, det_fin_two_of, adjugate_fin_two_of,
    Ring.inverse_eq_inv, mulVec, dotProduct, Fin.sum_univ_succ, Matrix.smul_apply]
  have hn' : 1 - r ^ 2 ≠ 0 := by simpa only [pow_two] using hn
  field_simp [hn, hn', hp]
  ring

-- Approaching correlation −1 from above preserves positive definiteness. The determinant
-- tends to zero while the information diverges; no inverse at the limiting matrix is needed.
example {t : ℝ} (ht : t ∈ Ioo 0 1) : (pair (t - 1)).PosDef ∧
    (pair (t - 1)).det = t * (2 - t) ∧
    linearFisherInformation ![1, 1] (pair (t - 1)) = 2 / t := by
  obtain ⟨h0, h1⟩ := ht
  refine ⟨pair_posDef ⟨by linarith, by linarith⟩, ?_, ?_⟩
  · simp [pair, det_fin_two_of]
    ring
  · rw [pair_information (by linarith) (by linarith)]
    congr 1
    ring

-- Both signs, compared with independent noise. The endpoints are nonsingular.
example : linearFisherInformation ![1, 1] (pair (-(1 / 2))) = 4 ∧
    linearFisherInformation ![1, 1] (pair 0) = 2 ∧
    linearFisherInformation ![1, 1] (pair (1 / 2)) = 4 / 3 ∧
    (pair (-(1 / 2))).det = 3 / 4 := by
  norm_num [pair, linearFisherInformation,
    Matrix.inv_def, det_fin_two_of, adjugate_fin_two_of, Ring.inverse_eq_inv,
    mulVec, dotProduct, Fin.sum_univ_succ, Matrix.smul_apply]

-- On the entire allowed correlation interval the left endpoint is optimal, not singular.
example : IsMaxOn (fun r => linearFisherInformation ![1, 1] (pair r))
    (Icc (-(1 / 2) : ℝ) (1 / 2)) (-(1 / 2)) := by
  intro r hr
  obtain ⟨hlo, hhi⟩ := hr
  change linearFisherInformation ![1, 1] (pair r) ≤ linearFisherInformation _ _
  rw [pair_information (by linarith) (by linarith), pair_information (by norm_num) (by norm_num)]
  apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
  linarith

private def triple (r : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![1, r, r; r, 1, r; r, r, 1]

private theorem triple_posDef {r : ℝ} (hr : r ∈ Ioo (-(1 / 2)) 1) : (triple r).PosDef := by
  apply posDef_iff_dotProduct_mulVec.mpr
  constructor
  · apply Matrix.IsHermitian.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [triple]
  · intro x hx
    have hpos : 0 < (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
      simpa only [star_trivial, dotProduct, Fin.sum_univ_three, pow_two] using
        (dotProduct_self_star_pos_iff.mpr hx)
    have hdiff := add_nonneg (add_nonneg (sq_nonneg (x 0 - x 1)) (sq_nonneg (x 1 - x 2)))
      (sq_nonneg (x 2 - x 0))
    simp [triple, dotProduct, mulVec, Fin.sum_univ_three, star_trivial]
    rcases le_or_gt 0 r with hr' | hr'
    · nlinarith only [mul_pos (sub_pos.mpr hr.2) hpos, mul_nonneg hr' (sq_nonneg (x 0 + x 1 + x 2))]
    · have hlow : 0 < 1 + 2 * r := by linarith [hr.1]
      nlinarith only [mul_pos hlow hpos, mul_nonneg (neg_nonneg.mpr hr'.le) hdiff]

example : (triple (-(1 / 4))).PosDef ∧ (triple (1 / 4)).PosDef :=
  ⟨triple_posDef (by constructor <;> norm_num), triple_posDef (by constructor <;> norm_num)⟩

-- All three tuning slopes are positive. The two correlated matrices have positive determinants,
-- and opposite-sign correlations help while matching-sign correlations hurt in this example.
example : linearFisherInformation ![1, 1, 1] (triple (-(1 / 4))) = 6 ∧
    linearFisherInformation ![1, 1, 1] (triple 0) = 3 ∧
    linearFisherInformation ![1, 1, 1] (triple (1 / 4)) = 2 ∧
    (triple (-(1 / 4))).det = 25 / 32 ∧ (triple (1 / 4)).det = 27 / 32 := by
  norm_num [linearFisherInformation, triple, Matrix.inv_def, det_fin_three, adjugate_fin_three_of,
    Ring.inverse_eq_inv, mulVec, dotProduct, Fin.sum_univ_succ, Matrix.smul_apply]
