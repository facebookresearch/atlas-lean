/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.PenalizedWeightedMedianMendelianRandomization

/-!
# Tests for the penalized weighted median Mendelian randomization estimator

* `penalizedWeight_spec` needs no ordering of the ratio estimates: with unit inverse-variance
  weights the penalized weights are positive and sum to `1`, and with a single variant the
  penalized weight is `1`.
* For two variants whose ratio estimates `0` and `1` are listed in the order `1, 0`, a
  permutation the estimator's statement does not accept, the penalized weights carried along
  the permutation still sum to `1`.
* The estimator with the identity permutation, on increasing ratio estimates, is the weighted
  median estimator with the penalized weights.
* The penalty factor halves at `1 / 40` and is `1` at `1 / 10`.
-/

namespace PenalizedWeightedMedianMendelianRandomizationTest

open WantedExt.Biology.StatisticalGenetics.PenalizedWeightedMedianMendelianRandomizationWanted
open WantedExt.Biology.StatisticalGenetics.WeightedMedianMendelianRandomizationWanted
  (weightedMedianMREstimator)
open MathlibExt.Biology.StatisticalGenetics.MendelianRandomization (ratioEstimate ivwWeight)

-- Unit exposure associations and standard errors give unit inverse-variance weights.
theorem ivwWeight_one {n : ℕ} (j : Fin (n + 1)) :
    ivwWeight (fun _ => (1 : ℝ)) (fun _ => 1) j = 1 := by
  simp [ivwWeight]

-- With unit inverse-variance weights, the penalized weights are positive and sum to `1`, for
-- any outcome associations and with no ordering of the ratio estimates.
example {n : ℕ} (bY : Fin (n + 1) → ℝ) :
    (∀ j, 0 < penalizedWeight (fun _ => 1) bY (fun _ => 1) j) ∧
      ∑ j, penalizedWeight (fun _ => 1) bY (fun _ => 1) j = 1 :=
  let h := penalizedWeight_spec (fun _ => 1) bY (fun _ => 1) fun j => by
    rw [ivwWeight_one]
    exact one_pos
  ⟨h.2.2.1, h.2.2.2.1⟩

-- With a single variant, the penalized weight is `1`.
example (bX bY se : Fin 1 → ℝ) (hw : ∀ j, 0 < ivwWeight bX se j) :
    penalizedWeight bX bY se 0 = 1 := by
  simpa using (penalizedWeight_spec bX bY se hw).2.2.2.1

/-- Exposure associations `1, 1`. -/
noncomputable def bX₂ : Fin 2 → ℝ := fun _ => 1

/-- Outcome associations `0, 1`, so the ratio estimates are `0, 1`. -/
noncomputable def bY₂ : Fin 2 → ℝ := ![0, 1]

-- Listing the ratio estimates `0, 1` in the order `1, 0` is not monotone, so the estimator's
-- statement does not accept this permutation.
example : ¬ Monotone (fun j => ratioEstimate bX₂ bY₂ (Equiv.swap 0 1 j)) := by
  intro h
  have h01 := h (show (0 : Fin 2) ≤ 1 by decide)
  norm_num [ratioEstimate, bX₂, bY₂, Equiv.swap_apply_left, Equiv.swap_apply_right] at h01

-- The penalized weights, carried along that permutation, still sum to `1`.
example : ∑ j, penalizedWeight bX₂ bY₂ (fun _ => 1) (Equiv.swap 0 1 j) = 1 := by
  rw [Equiv.sum_comp]
  exact (penalizedWeight_spec bX₂ bY₂ (fun _ => 1) fun j => by
    simp [ivwWeight, bX₂]).2.2.2.1

-- On increasing ratio estimates, the identity permutation is accepted, and the estimator is
-- the weighted median estimator with the penalized weights.
example :
    (penalizedWeightedMedianMREstimator bX₂ bY₂ (fun _ => 1) (Equiv.refl _)
        (fun j => by simp [ivwWeight, bX₂])
        (fun i j hij => by
          fin_cases i <;> fin_cases j <;> simp_all [ratioEstimate, bX₂, bY₂])).1 =
      weightedMedianMREstimator bX₂ bY₂ (penalizedWeight bX₂ bY₂ (fun _ => 1))
        (Equiv.refl _) :=
  rfl

-- The penalty factor halves at `1 / 40` and is `1` at `1 / 10`.
example : penaltyFactor (1 / 40) = 1 / 2 := by
  norm_num [penaltyFactor]

example : penaltyFactor (1 / 10) = 1 := by
  norm_num [penaltyFactor]

end PenalizedWeightedMedianMendelianRandomizationTest
