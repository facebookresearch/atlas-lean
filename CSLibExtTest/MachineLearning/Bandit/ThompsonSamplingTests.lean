/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.Bandit.ThompsonSampling

/-! # Checks on Bernoulli Thompson allocation -/

open MeasureTheory ProbabilityTheory Cslib.MachineLearning.Bandit
open scoped ENNReal

namespace CSLibExtTest.MachineLearning.Bandit.ThompsonSampling

-- Identical prior laws still give the diagonal mass zero.
example (h : History 2 0) : ∀ᵐ q ∂thompsonDraw h, q 0 ≠ q 1 := by
  filter_upwards [thompsonDraw_ae_injective h] with q hq
  exact fun he ↦ (by decide : (0 : Fin 2) ≠ 1) (hq he)

-- One success on the first arm changes only that arm's success prediction.
example : (Cslib.MachineLearning.Bayesian.binomialKernel 1 ∘ₘ
    (thompsonDraw (fun _ : Fin 1 ↦ ((0 : Fin 2), (1 : ℝ)))).map (Function.eval 0)) {1} =
      ENNReal.ofReal (2 / 3) := by
  rw [thompsonDraw_predictive]
  norm_num [successCount, pullCount]

example : (Cslib.MachineLearning.Bayesian.binomialKernel 1 ∘ₘ
    (thompsonDraw (fun _ : Fin 1 ↦ ((0 : Fin 2), (1 : ℝ)))).map (Function.eval 1)) {1} =
      ENNReal.ofReal (1 / 2) := by
  rw [thompsonDraw_predictive]
  norm_num [successCount, pullCount]

-- No comparison is needed for one arm, even at a nonempty history.
example {t : ℕ} (h : History 1 t) : thompsonSampling.kernel t h {(0 : Fin 1)} = 1 := by
  rw [thompsonSampling_probability_matching]
  simpa only [show {q : Fin 1 → ℝ | ∀ j, j ≠ 0 → q j < q 0} = Set.univ by
    ext q; simp [Fin.fin_one_eq_zero]] using (measure_univ (μ := thompsonDraw h))

end CSLibExtTest.MachineLearning.Bandit.ThompsonSampling
