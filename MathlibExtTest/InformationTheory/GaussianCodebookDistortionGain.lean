/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.GaussianCodebookDistortionGain
import Mathlib.Tactic.NormNum

open InformationTheory MeasureTheory ProbabilityTheory

-- One message cannot improve on the zero reconstruction in mean square,
-- even if its sole reconstruction vector is nonzero.
example {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    (n : ℝ) ≤ ∫ x : EuclideanSpace ℝ (Fin n), ‖x - v‖ ^ 2
      ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  have h := gaussian_codebook_distortion_gain (M := 1) (fun _ => v)
    (fun _ => (0 : Fin 1)) measurable_const
  simpa using h.2.1

-- Two adaptive messages: saving at least 2 log 8 in total squared error
-- has probability at most 1/4, for every codebook and measurable encoder.
example {n : ℕ} (c : Fin 2 → EuclideanSpace ℝ (Fin n))
    (e : EuclideanSpace ℝ (Fin n) → Fin 2) (he : Measurable e) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).real
      {x | Real.log 8 ≤ (‖x‖ ^ 2 - ‖x - c (e x)‖ ^ 2) / 2} ≤ 1 / 4 := by
  have h := (gaussian_codebook_distortion_gain c e he).2.2 (Real.log 8)
  rw [Real.exp_log (by norm_num : (0 : ℝ) < 8)] at h
  norm_num at h ⊢; assumption
