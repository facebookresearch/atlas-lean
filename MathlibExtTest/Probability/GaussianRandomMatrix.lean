/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.GaussianRandomMatrix
import Mathlib.Tactic

/-!
# Checks for the Gaussian matrix tail bound

In the one-entry case the singular value is the absolute value of that entry.
-/

open MeasureTheory ProbabilityTheory Matrix
open MathlibExt.Probability.GaussianRandomMatrixWanted

example (δ : ℝ) (hδ : 0 ≤ δ) :
    (Measure.pi fun _ : Fin 1 × Fin 1 => gaussianReal 0 1).real
      {x | 2 + δ ≤ |x (0, 0)|} ≤ Real.exp (-δ ^ 2 / 2) := by
  have h := measureReal_sigmaMax_ge_le 1 1 hδ
  refine le_trans ?_ (h.trans_eq (by simp))
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro x hx
  refine ⟨(1 : Fin 1 → ℝ), one_ne_zero, ?_⟩
  change 2 + δ ≤ |x (0, 0)| at hx
  have hsq := pow_le_pow_left₀ (by linarith : 0 ≤ 2 + δ) hx 2
  rw [sq_abs] at hsq
  simpa [Matrix.mulVec, dotProduct, show 1 + δ + 1 = 2 + δ by ring] using hsq
