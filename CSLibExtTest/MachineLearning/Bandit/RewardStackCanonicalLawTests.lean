/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.Bandit.RewardStackCanonicalLaw

/-!
# Equality in law of the reward-stack and canonical bandit models: tests

Checks on deterministic policies, the source's model, whose kernels are point masses at measurable
functions of the history: the history of the reward-stack model has the canonical law, so the
pull counts have the same law in the two models, and the regret is the expected regret computed
in the reward-stack model.
-/

namespace CSLibExtTest.MachineLearning.Bandit.RewardStackCanonicalLaw

open MeasureTheory ProbabilityTheory Cslib.MachineLearning.Bandit

variable {k : ℕ} (ν : StochasticBandit k)

/-- The deterministic policy that pulls arm `f t h` after a history `h` of `t` rounds. -/
noncomputable def detPolicy (f : (t : ℕ) → History k t → Fin k) (hf : ∀ t, Measurable (f t)) :
    Policy k where
  kernel t := Kernel.deterministic (f t) (hf t)
  isMarkovKernel_kernel _ := inferInstance

/-- For a deterministic policy, the history of the reward-stack model has the canonical law. -/
theorem map_snd_rewardStackLaw_detPolicy (f : (t : ℕ) → History k t → Fin k)
    (hf : ∀ t, Measurable (f t)) (n : ℕ) :
    (rewardStackLaw ν (detPolicy f hf) n).map Prod.snd = canonicalLaw ν (detPolicy f hf) n := by
  exact map_snd_rewardStackLaw ν (detPolicy f hf) n

/-- For a deterministic policy, the pull count of each arm has the same law in the reward-stack
model and in the canonical model. -/
example (f : (t : ℕ) → History k t → Fin k) (hf : ∀ t, Measurable (f t)) (n : ℕ) (i : Fin k) :
    (rewardStackLaw ν (detPolicy f hf) n).map (fun p ↦ pullCount i p.2) =
      (canonicalLaw ν (detPolicy f hf) n).map (pullCount i) := by
  have h : (fun p : (ℕ → Fin k → ℝ) × History k n ↦ pullCount i p.2) =
      (pullCount i) ∘ Prod.snd := rfl
  rw [h, ← Measure.map_map (measurable_pullCount i) measurable_snd,
    map_snd_rewardStackLaw]

/-- For a deterministic policy, the regret is `n μ*` minus the expected total reward in the
reward-stack model. -/
example [NeZero k] (f : (t : ℕ) → History k t → Fin k) (hf : ∀ t, Measurable (f t)) (n : ℕ) :
    regret ν (detPolicy f hf) n =
      n * ν.maxMean - ∫ p, ∑ t, (p.2 t).2 ∂rewardStackLaw ν (detPolicy f hf) n := by
  have hfm : AEStronglyMeasurable (fun h : History k n ↦ ∑ t, (h t).2)
      ((rewardStackLaw ν (detPolicy f hf) n).map Prod.snd) :=
    Measurable.aestronglyMeasurable (Finset.measurable_sum _ fun t _ ↦
      measurable_snd.comp (measurable_pi_apply t))
  unfold regret
  congr 1
  rw [← map_snd_rewardStackLaw,
    MeasureTheory.integral_map measurable_snd.aemeasurable hfm]

end CSLibExtTest.MachineLearning.Bandit.RewardStackCanonicalLaw
