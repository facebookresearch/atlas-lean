/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.Bandit.DeterministicPolicy

/-!
# Deterministic policy tests

The policy that always pulls arm `0`: on every stacks its run pulls arm `0` in every round and
reads the rewards of arm `0`'s stack in order, its reward-stack law is the image of the law of the
stacks under the run, and its expected pull count of arm `0` under the canonical law is the
horizon.
-/

namespace CSLibExtTest.MachineLearning.Bandit.DeterministicPolicy

open MeasureTheory ProbabilityTheory Finset Cslib.MachineLearning.Bandit

variable {k : ℕ} [NeZero k] (ν : StochasticBandit k)

/-- The choice of arm `0` after every history. -/
def always (t : ℕ) (_ : History k t) : Fin k := 0

theorem measurable_always (t : ℕ) : Measurable (always (k := k) t) := measurable_const

/-- The policy that always pulls arm `0`. -/
noncomputable def alwaysPolicy : Policy k where
  kernel t := Kernel.deterministic (always t) (measurable_always t)
  isMarkovKernel_kernel t := Kernel.isMarkovKernel_deterministic (measurable_always t)

/-- The run pulls arm `0` in every round. -/
theorem pullCount_detRun_always (x : ℕ → Fin k → ℝ) :
    ∀ n, pullCount 0 (detRun always x n) = n
  | 0 => by simp [pullCount]
  | n + 1 => by
    rw [detRun_succ, pullCount_snoc, pullCount_detRun_always x n]
    simp [always]

/-- Its reward in round `n + 1` is the entry `n` of arm `0`'s stack. -/
example (x : ℕ → Fin k → ℝ) (n : ℕ) :
    (detRun always x (n + 1) (Fin.last n)).2 = x n 0 := by
  rw [detRun_succ, Fin.snoc_last]
  simp only [always, pullCount_detRun_always]

/-- The reward-stack law is the image of the law of the stacks under the run. -/
example (n : ℕ) : rewardStackLaw ν alwaysPolicy n =
    (Measure.infinitePi fun _ : ℕ ↦ Measure.pi ν.law).map fun x ↦ (x, detRun always x n) :=
  rewardStackLaw_eq_map_detRun ν alwaysPolicy measurable_always (fun _ ↦ rfl) n

/-- The expected pull count of arm `0` under the canonical law is the horizon. -/
example (n : ℕ) : ∫ h, (pullCount 0 h : ℝ) ∂canonicalLaw ν alwaysPolicy n = n := by
  rw [integral_canonicalLaw_eq_integral_detRun ν alwaysPolicy measurable_always (fun _ ↦ rfl) n
    (g := fun h ↦ (pullCount 0 h : ℝ))
    ((measurable_of_countable Nat.cast).comp (measurable_pullCount 0))]
  simp [pullCount_detRun_always]

end CSLibExtTest.MachineLearning.Bandit.DeterministicPolicy
