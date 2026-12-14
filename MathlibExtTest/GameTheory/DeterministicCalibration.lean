/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.DeterministicCalibration
import Mathlib.Data.Fin.VecNotation

/-! # Exact tests for deterministic calibration -/

open Finset
open MathlibExt.GameTheory.DeterministicCalibration
open MathlibExt.GameTheory.CalibrationWanted (calibrationScore)

/-- The two adversaries deliberately break the tie at `1/2` in opposite directions. -/
example : thresholdOutcome (1 / 2) = true ∧ strictThresholdOutcome (1 / 2) = false := by
  norm_num [thresholdOutcome, strictThresholdOutcome]

/-- Two rounds with the same forecast of `1/2` attain the squared lower bound. -/
example : realCalibrationScore (fun _ : Fin 2 => 1 / 2)
    (thresholdOutcome ∘ fun _ : Fin 2 => 1 / 2) = 1 / 4 :=
  (realCalibrationScore_threshold_lower_bound _).2.mpr fun _ => rfl

/-- A single forecast away from the tie makes the squared bound strict. -/
example : 1 / 4 < realCalibrationScore ![1 / 2, 0] (thresholdOutcome ∘ ![1 / 2, 0]) := by
  obtain ⟨hle, heq⟩ := realCalibrationScore_threshold_lower_bound (![1 / 2, 0] : Fin 2 → ℝ)
  refine lt_of_le_of_ne hle fun h => ?_
  have hzero := heq.mp h.symm (1 : Fin 2)
  norm_num at hzero

/-- The two forecasts of `0` have mixed outcomes. On a grid with three points the unused middle
point contributes zero to the existing score; the score over just the used values is `1/6`. -/
example : realCalibrationScore ![0, 0, 1] ![true, false, true] = 1 / 6 := by
  have hf : (![0, 0, 1] : Fin 3 → ℝ) =
      fun s => ((![0, 0, 2] : Fin 3 → Fin 3) s : ℝ) / ((2 : ℕ) : ℝ) := by
    funext s
    fin_cases s <;> norm_num
  rw [hf, realCalibrationScore_eq_calibrationScore (k := 2) ![0, 0, 2] ![true, false, true],
    calibrationScore, Fin.sum_univ_three]
  norm_num [Fin.sum_univ_three, Finset.card_filter, -Finset.sum_boole]

/-- An odd grid of denominator `3` omits `1/2`. The forecasts `1/3, 1/3, 2/3` score `4/9`
against the threshold adversary, strictly above `1/4`. -/
example : realCalibrationScore ![1 / 3, 1 / 3, 2 / 3]
    (thresholdOutcome ∘ ![1 / 3, 1 / 3, 2 / 3]) = 4 / 9 := by
  have hf : (![1 / 3, 1 / 3, 2 / 3] : Fin 3 → ℝ) =
      fun s => ((![1, 1, 2] : Fin 3 → Fin 4) s : ℝ) / ((3 : ℕ) : ℝ) := by
    funext s
    fin_cases s <;> norm_num
  have hx : thresholdOutcome ∘ ![1 / 3, 1 / 3, 2 / 3] = ![true, true, false] := by
    funext s
    fin_cases s <;> norm_num [Function.comp_apply, thresholdOutcome]
  rw [hx, hf, realCalibrationScore_eq_calibrationScore (k := 3) ![1, 1, 2] ![true, true, false],
    calibrationScore, Fin.sum_univ_four]
  norm_num [Finset.card_filter, Fin.sum_univ_three, -Finset.sum_boole]

/-- The `ℓ₁` score also handles forecasts outside `[0, 1]`, including a repeated bucket. -/
example : l1CalibrationError ![-1, -1, 2] (strictThresholdOutcome ∘ ![-1, -1, 2]) = 2 := by
  classical
  rw [l1CalibrationError]
  have hrange : univ.image (![-1, -1, 2] : Fin 3 → ℝ) = {-1, 2} := by
    ext p
    simp [Fin.exists_fin_succ, eq_comm]
  rw [hrange]
  norm_num [Finset.sum_filter, Fin.sum_univ_three, Function.comp_apply, strictThresholdOutcome,
    Finset.card_filter, -Finset.sum_boole]

/-- Opposite signed errors cancel within a bucket before the absolute value is taken. -/
example : l1CalibrationError (fun _ : Fin 2 => 1 / 2) ![true, false] = 0 := by
  classical
  rw [l1CalibrationError]
  have hrange : univ.image (fun _ : Fin 2 => (1 / 2 : ℝ)) = {1 / 2} := by
    ext p
    simp [eq_comm]
  rw [hrange]
  norm_num [Fin.sum_univ_two, Finset.card_filter, -Finset.sum_boole]

/-- Empty histories carry no error; the threshold lower bounds require a positive horizon. -/
example (f : Fin 0 → ℝ) (x : Fin 0 → Bool) :
    realCalibrationScore f x = 0 ∧ l1CalibrationError f x = 0 := by
  simp [realCalibrationScore, l1CalibrationError]

/-- An allowed forecast that is never used contributes nothing: with allowed forecasts
`0, 1/2, 1`, forecasts `1/2, 1/2, 1` and bits `1, 1, 0`, the calibration error is
`|2 - 1| + |0 - 1| = 2`. -/
example : (3 : ℝ) * l1CalibrationError (![1 / 2, 1 / 2, 1] : Fin 3 → ℝ) ![true, true, false] =
    2 := by
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
    mul_l1CalibrationError_eq_sum {0, 1 / 2, 1} (by intro t; fin_cases t <;> simp),
    sum_insert (by norm_num), sum_insert (by norm_num), sum_singleton]
  simp only [card_filter, Fin.sum_univ_three]
  norm_num
