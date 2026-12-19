/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BranchingProcess.QuadraticFractionalLinear
import MathlibExtTest.Probability.BranchingProcess.FractionalLinearBounds
import Batteries.Tactic.Lint

open MeasureTheory Set MathlibExt.Probability MathlibExt.Probability.GaltonWatson
open MathlibExtTest.Probability.BranchingProcess.FractionalLinearBounds

namespace MathlibExtTest.Probability.BranchingProcess.QuadraticFractionalLinear

-- At the singular endpoint the totalized cubic threshold is 1/2, not a valid test.
example : ¬ fracLinearThreshold (1 / 4) 0 ≤ 1 / 8 := by norm_num [fracLinearThreshold]

/-- The law with masses `(1/8, 5/8, 1/4)` at `0, 1, 2` and no other mass.

Sources: Test parameters chosen here for Bürger, arXiv:2503.21403v2, Remark 4.13. -/
private noncomputable abbrev ν := law4 (1 / 8) (5 / 8) (1 / 4) 0

private instance : IsProbabilityMeasure ν :=
  isProbabilityMeasure_law4 (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num)

private lemma masses (k : ℕ) : ν.real {k} = mass4 (1 / 8) (5 / 8) (1 / 4) 0 k :=
  law4_real (by norm_num) (by norm_num) (by norm_num) le_rfl k

private lemma support (k : ℕ) (hk : 3 ≤ k) : ν {k} = 0 := by
  rcases hk.eq_or_lt with rfl | hk
  · rw [← measureReal_eq_zero_iff, masses]; rfl
  · exact law4_four_le _ _ _ _ k hk

example : pgf id ν 0 - fracLinearMatch (extinctionProb ν) (extinctionRate ν) 0 = 1 / 72 := by
  rw [pgf_sub_fracLinearMatch_of_quadratic support (by rw [masses]; norm_num [mass4])
    (by rw [masses, masses]; norm_num [mass4]) ⟨le_rfl, zero_le_one⟩, masses, masses]
  norm_num [mass4]

example (n : ℕ) : (1 / 2 : ℝ) * (1 - (7 / 8 : ℝ) ^ n) / (1 - (7 / 8 : ℝ) ^ n * (1 / 2)) ≤
    (law ν n).real {0} := by
  have ha : 0 < ν.real {0} := by rw [masses]; norm_num [mass4]
  have hab : ν.real {0} < ν.real {2} := by rw [masses, masses]; norm_num [mass4]
  have hzero : ν.real {3} = 0 := by rw [masses]; rfl
  have h := (law_real_zero_lower_bound_iff_of_atMostThree
    (fun k hk => support k (by omega)) ha (by simpa [hzero] using hab)).2 (Or.inl hzero) n
  obtain ⟨hq, hγ⟩ := extinctionProb_extinctionRate_of_quadratic support ha hab
  rw [hq, hγ, masses, masses] at h
  norm_num [mass4] at h ⊢
  exact h

end MathlibExtTest.Probability.BranchingProcess.QuadraticFractionalLinear

#lint only unusedArguments in MathlibExt.Probability.BranchingProcess.QuadraticFractionalLinear
