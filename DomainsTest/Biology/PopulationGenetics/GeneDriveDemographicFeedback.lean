/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.GeneDriveDemographicFeedback

/-!
# Tests for gene-drive demographic feedback

These examples specialize the frequency and total-density equations and check fixation limits
above, at, and below the eradication threshold. They also exercise the bistable reaction at a
positive density whose birth rate differs from one.

Source: L. Girardin and F. Débarre, "Demographic feedbacks can hamper the spatial spread of a
gene drive", J. Math. Biol. 83 (2021), Section 1.6, Systems (9) and (10),
https://doi.org/10.1007/s00285-021-01702-2.
-/

open Filter Topology
open WantedExt.Biology.GeneDriveDemographicFeedbackWanted

namespace DomainsTest.Biology.GeneDriveDemographicFeedback

example (D O : ℝ → ℝ → ℝ) (h : IsDensitySolution 4 (3 / 4) D O)
    (t x : ℝ) (ht : 0 < t) (hn : 0 < totalDensity D O t x) :
    HasDerivAt (fun u => driveFrequency D O u x)
      (deriv (deriv (driveFrequency D O t)) x +
        2 * deriv (fun y => Real.log (totalDensity D O t y)) x *
          deriv (driveFrequency D O t) x +
        birthRate 4 (totalDensity D O t x) * (3 / 4) * driveFrequency D O t x *
          (1 - driveFrequency D O t x) * (driveFrequency D O t x - 2 / 3)) t := by
  have hf := (geneDrive_demographicFeedback 4 (3 / 4) (by norm_num) (by norm_num)
    (by norm_num)).1 D O h t ht x hn
  norm_num only at hf
  exact hf.2.2.2.2.2.2.1

example (D O : ℝ → ℝ → ℝ) (h : IsDensitySolution 4 (3 / 4) D O)
    (t x : ℝ) (ht : 0 < t) (hn : 0 < totalDensity D O t x) :
    HasDerivAt (fun u => totalDensity D O u x)
      (deriv (deriv (totalDensity D O t)) x + totalDensity D O t x *
        ((1 / 4 + (3 / 4) * (1 - driveFrequency D O t x) ^ 2) *
          birthRate 4 (totalDensity D O t x) - 1)) t := by
  have hf := (geneDrive_demographicFeedback 4 (3 / 4) (by norm_num) (by norm_num)
    (by norm_num)).1 D O h t ht x hn
  norm_num only at hf
  exact hf.2.2.2.2.2.2.2

example (u : ℝ → ℝ) (hc : ContinuousOn u (Set.Ici 0)) (hu : 0 < u 0)
    (hd : ∀ t, 0 < t → HasDerivAt u (driveReaction 4 (3 / 4) (u t) 0) t) :
    Tendsto u atTop (𝓝 (1 / 4)) := by
  have h := (geneDrive_demographicFeedback 4 (3 / 4) (by norm_num) (by norm_num)
    (by norm_num)).2.1 u hc hu hd
  norm_num at h
  exact h

example (u : ℝ → ℝ) (hc : ContinuousOn u (Set.Ici 0)) (hu : 0 < u 0)
    (hd : ∀ t, 0 < t → HasDerivAt u (driveReaction 3 (3 / 4) (u t) 0) t) :
    Tendsto u atTop (𝓝 0) := by
  have h := (geneDrive_demographicFeedback 3 (3 / 4) (by norm_num) (by norm_num)
    (by norm_num)).2.1 u hc hu hd
  norm_num at h
  exact h

example (u : ℝ → ℝ) (hc : ContinuousOn u (Set.Ici 0)) (hu : 0 < u 0)
    (hd : ∀ t, 0 < t → HasDerivAt u (driveReaction 2 (3 / 4) (u t) 0) t) :
    Tendsto u atTop (𝓝 0) := by
  exact ((geneDrive_demographicFeedback 2 (3 / 4) (by norm_num) (by norm_num)
    (by norm_num)).2.1 u hc hu hd).2 (by norm_num)

example : selection (3 / 4) (1 / 3) = -1 / 18 := by
  have h := (geneDrive_demographicFeedback 2 (3 / 4) (by norm_num) (by norm_num)
    (by norm_num)).2.2.1 (1 / 3)
  norm_num at h
  simpa only [neg_div] using h

example (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    birthRate 2 (1 / 2) * selection (3 / 4) p = 0 ↔
      p = 0 ∨ p = 2 / 3 ∨ p = 1 := by
  have h := ((geneDrive_demographicFeedback 2 (3 / 4) (by norm_num) (by norm_num)
    (by norm_num)).2.2.2 (by norm_num)).2.2 (1 / 2) (by norm_num [birthRate])
  norm_num only at h
  exact h.1 p hp

example : birthRate 2 (1 / 2) * selection (3 / 4) (1 / 3) < 0 := by
  have h := ((geneDrive_demographicFeedback 2 (3 / 4) (by norm_num) (by norm_num)
    (by norm_num)).2.2.2 (by norm_num)).2.2 (1 / 2) (by norm_num [birthRate])
  exact h.2.1 (1 / 3) (by norm_num)

example : 0 < birthRate 2 (1 / 2) * selection (3 / 4) (5 / 6) := by
  have h := ((geneDrive_demographicFeedback 2 (3 / 4) (by norm_num) (by norm_num)
    (by norm_num)).2.2.2 (by norm_num)).2.2 (1 / 2) (by norm_num [birthRate])
  exact h.2.2.1 (5 / 6) (by norm_num)

example :
    deriv (fun p => birthRate 2 (1 / 2) * selection (3 / 4) p) 0 < 0 ∧
    deriv (fun p => birthRate 2 (1 / 2) * selection (3 / 4) p) 1 < 0 ∧
    0 < deriv (fun p => birthRate 2 (1 / 2) * selection (3 / 4) p) (2 / 3) := by
  have h := ((geneDrive_demographicFeedback 2 (3 / 4) (by norm_num) (by norm_num)
    (by norm_num)).2.2.2 (by norm_num)).2.2 (1 / 2) (by norm_num [birthRate])
  norm_num only at h
  exact h.2.2.2

end DomainsTest.Biology.GeneDriveDemographicFeedback
