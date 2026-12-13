/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Bandit.TrackAndStopWindow
import Mathlib.Tactic

/-! # Finite-window tracking with two arms and a constant target -/

open MeasureTheory ProbabilityTheory Filter Cslib.MachineLearning.Bandit

-- Even though the rule forces exploration of both arms, its fraction of pulls of arm one
-- eventually stays below 1/10 almost surely at each horizon for this zero-weight target.
example (ν : StochasticBandit 2) : ∀ᶠ t : ℕ in atTop,
    ∀ᵐ ω ∂trajectoryLaw ν (dTrackingPolicy (fun _ _ => PMF.pure (0 : Fin 2))
      (fun _ _ => measurable_const)),
      (pullCount 1 (Trajectory.prefix t ω) : ℝ) / t < 1 / 10 := by
  obtain ⟨η, hη, -, h⟩ := ae_dTracking_window ν (fun _ _ => PMF.pure (0 : Fin 2))
    (fun _ _ => measurable_const) (PMF.pure 0) (ε := 1 / 10) (by norm_num)
  filter_upwards [h] with t ht
  filter_upwards [ht] with ω hω
  have hp := hω (fun _ _ _ a => le_add_of_nonneg_right hη.le) (1 : Fin 2)
  have ha : (PMF.pure (0 : Fin 2) (1 : Fin 2)).toReal = 0 := by simp
  rw [ha, sub_zero] at hp
  exact (abs_lt.mp hp).2
