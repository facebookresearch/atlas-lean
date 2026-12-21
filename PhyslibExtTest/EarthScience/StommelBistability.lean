/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.EarthScience.StommelBistability
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open EarthScience EarthScience.Stommel Filter Topology

namespace PhyslibExtTest.EarthScience

-- There is a globally defined nonnegative solution even starting at zero.
example (m : ℝ) (hm : 0 ≤ m) : ∃ z, Forward 3 m z ∧ z 0 = 0 ∧ ∀ t ≥ 0, 0 ≤ z t := by
  obtain ⟨z, hz, e⟩ := exists_forward (by norm_num : (0 : ℝ) < 3) hm (le_refl 0)
  exact ⟨z, hz, e, forward_nonneg (by norm_num) hm hz e.ge⟩

-- Two attracting equilibria of opposite transport signs occur on the open
-- interval, not at either switch, for parameter three.
example (m : ℝ) (hm : 0 ≤ m) :
    (∃ a b, a < 1 ∧ 1 < b ∧ Attracting 3 m a ∧ Attracting 3 m b) ↔
    1 < m ∧ m < 4 / 3 := by
  have h := (stommel_bistability_saddle_node_hysteresis 3 m (by norm_num) hm).2.2.2.1
  change (∃ a b, a < 1 ∧ 1 < b ∧ Attracting 3 m a ∧ Attracting 3 m b) ↔
    1 < (3 : ℝ) ∧ 1 < m ∧ m < foldForcing 3 at h
  exact h.trans (by norm_num [foldForcing])

-- The forcing-zero equilibrium is globally attracting at the critical parameter.
example : GlobalAttractor 1 0 0 := by
  obtain ⟨e, h, unique⟩ := ((stommel_bistability_saddle_node_hysteresis 1 0
    (by norm_num) (by norm_num)).2.2.2.2.1 le_rfl).2.2.2.2.2
  have eq := (unique 0 le_rfl).mp (by norm_num)
  subst e
  exact h

-- At the upper fold a rightward perturbation can escape, even though the
-- linearization there vanishes.
example : ¬ Stable 3 (4 / 3) (2 / 3) := by
  apply unstable_of_right (by norm_num) (by norm_num) (by norm_num)
    (show (0 : ℝ) < 1 / 3 by norm_num)
  intro y lo hi
  rw [drift, abs_of_nonneg (by linarith)]
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr lo.ne')]

end PhyslibExtTest.EarthScience
