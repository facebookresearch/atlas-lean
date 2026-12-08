/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.Bandit.GaussianMinimaxLowerBound
import CSLibExtTest.MachineLearning.Bandit.CanonicalModelTests

/-!
# Tests for the minimax regret lower bound for Gaussian bandits

* The smallest case `k = 2`, `n = 1`, for every policy: the bound is `√1 / 27 = 1/27`.
* Non-vacuity: a Gaussian bandit with the chosen means exists, so for the fixture policy
  `constPolicy 0` of the canonical bandit model tests, which always pulls the first arm, some
  two-armed Gaussian bandit with means in `[0, 1]` gives a positive regret over `n ≥ 1` rounds.
-/

open MeasureTheory ProbabilityTheory Cslib.MachineLearning.Bandit

namespace CSLibExtTest.MachineLearning.Bandit

/-- The case `k = 2`, `n = 1`: every policy has a Gaussian bandit with means in `[0, 1]` and
regret at least `1/27` over one round. -/
example (π : Policy 2) :
    ∃ μ : Fin 2 → ℝ, (∀ i, μ i ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ ν : StochasticBandit 2, (∀ i, ν.law i = gaussianReal (μ i) 1) →
        (1 : ℝ) / 27 ≤ regret ν π 1 := by
  obtain ⟨μ, hμ, h⟩ := exists_sqrt_div_le_regret_gaussianReal le_rfl le_rfl π
  refine ⟨μ, hμ, fun ν hν ↦ ?_⟩
  have := h ν hν
  norm_num at this
  exact this

/-- Non-vacuity: for `constPolicy 0`, which always pulls the first arm, and every horizon
`n ≥ 1`, some two-armed Gaussian bandit with means in `[0, 1]` gives a positive regret. -/
example (n : ℕ) (hn : 1 ≤ n) :
    ∃ ν : StochasticBandit 2, (∀ i, ∃ m ∈ Set.Icc (0 : ℝ) 1, ν.law i = gaussianReal m 1) ∧
      0 < regret ν (constPolicy 0) n := by
  obtain ⟨μ, hμ, h⟩ := exists_sqrt_div_le_regret_gaussianReal le_rfl hn (constPolicy (0 : Fin 2))
  let ν : StochasticBandit 2 := ⟨fun i ↦ gaussianReal (μ i) 1, fun _ ↦ inferInstance⟩
  refine ⟨ν, fun i ↦ ⟨μ i, hμ i, rfl⟩, lt_of_lt_of_le ?_ (h ν fun _ ↦ rfl)⟩
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have : 0 < ((2 : ℕ) - 1 : ℝ) * n := by norm_num; linarith
  positivity

end CSLibExtTest.MachineLearning.Bandit
