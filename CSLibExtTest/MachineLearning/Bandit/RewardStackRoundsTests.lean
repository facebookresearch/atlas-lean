/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.Bandit.RewardStackRounds

/-!
# Tests for the rounds of the reward-stack model
-/

open MeasureTheory ProbabilityTheory Finset Cslib.MachineLearning.Bandit
open scoped ENNReal

namespace CSLibExtTest.MachineLearning.Bandit.RewardStackRounds

/- A history of three rounds of a two-armed bandit: arms `0`, `1`, `0`. -/
noncomputable def h₃ : History 2 3 := ![(0, 1), (1, 0), (0, 1)]

/- Over the first two rounds, arm `0` is chosen once, and over all three, twice. -/
example : pullCount (0 : Fin 2) (Fin.take 2 (by norm_num) h₃) = 1 := by
  rw [pullCount_take]
  decide

example : pullCount (0 : Fin 2) (Fin.take 3 le_rfl h₃) = 2 := by
  rw [pullCount_take]
  decide

/- Arm `0` is chosen at rounds `0` and `2` (counted from zero), with earlier pull counts `0` and
`1`: with `K = 1` only the first counts, within the bound `1`. -/
example :
    #{t : Fin 3 | (h₃ t).1 = 0 ∧ pullCount (0 : Fin 2) (Fin.take t t.isLt.le h₃) < 1} = 1 := by
  simp only [pullCount_take]
  decide

example (K : ℕ) :
    #{t : Fin 3 | (h₃ t).1 = 0 ∧ pullCount (0 : Fin 2) (Fin.take t t.isLt.le h₃) < K} ≤ K :=
  card_filter_pullCount_take_lt_le h₃ 0 K

/- Under the point mass at `h₃`, the expected pull count of arm `0` is the number of rounds in
which it is chosen. -/
example : ∫⁻ h, (pullCount (0 : Fin 2) h : ℝ≥0∞) ∂Measure.dirac h₃ =
    ∑ t : Fin 3, Measure.dirac h₃ {h : History 2 3 | (h t).1 = 0} :=
  lintegral_pullCount _ 0

end CSLibExtTest.MachineLearning.Bandit.RewardStackRounds
