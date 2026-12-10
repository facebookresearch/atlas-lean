/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.GaussianCommitComparison.AlternatingExperiment

public section

open MeasureTheory ProbabilityTheory Cslib.MachineLearning.Bandit
open Cslib.MachineLearning.Bandit.GaussianCommitComparison

namespace CSLibExtTest.MachineLearning.Bandit.GaussianCommitComparison

-- A concrete strategy on every horizon, including odd horizons with an unfinished final pair.
private noncomputable def fixedPolicy (f : ℕ → Fin 2) : Policy 2 where
  kernel t := Kernel.const _ (Measure.dirac (f t))
  isMarkovKernel_kernel _ := inferInstance

private lemma fixed_pulls (f : ℕ → Fin 2) (ν : StochasticBandit 2) (j : ℕ) :
    ∀ᵐ ω ∂trajectoryLaw ν (fixedPolicy f), (ω j).1 = f j := by
  let P := trajectoryLaw ν (fixedPolicy f)
  let last := Fin.last j
  let eval := fun h : History 2 (j+1) ↦ (h last).1
  have he : Measurable eval := (measurable_pi_apply last).fst
  have hmap : P.map (fun ω ↦ (ω j).1) = Measure.dirac (f j) := by
    change P.map (eval ∘ Trajectory.prefix (j+1)) = _
    rw [← Measure.map_map he (Trajectory.measurable_prefix _), map_prefix_trajectoryLaw]
    have h := map_take_action_canonicalLaw ν (fixedPolicy f) last
    have hs := congrArg (Measure.map Prod.snd) h
    rw [Measure.map_map measurable_snd (History.measurable_take_action _)] at hs
    refine hs.trans ?_
    change ((canonicalLaw ν (fixedPolicy f) j ⊗ₘ Kernel.const _ (Measure.dirac (f j))).snd) = _
    rw [Measure.compProd_const]; simp
  have hae : ∀ᵐ b ∂P.map (fun ω ↦ (ω j).1), b = f j := by rw [hmap]; simp
  exact ae_of_ae_map ((measurable_pi_apply j).fst.aemeasurable) hae

private noncomputable def commitAfterPairs (T q : ℕ) (i : Fin 2) : AlternatingExperiment T where
  policy := fixedPolicy (fun j ↦ if j < 2*q then alternatingArm j else i)
  stop _ := ↑(2*q)
  stopping := isStoppingTime_const _ _
  even_stop := by
    intro ω n hn
    have h : 2 * q = n := WithTop.coe_injective hn
    exact h ▸ even_two_mul q
  decision _ := i
  measurable_decision := measurable_const
  follows μ := by
    apply ae_all_iff.mpr; intro j
    filter_upwards [fixed_pulls (fun l ↦ if l < 2*q then alternatingArm l else i)
      (gaussianArms μ) j]
      with ω hω
    intro _
    have hc : ((j : WithTop ℕ) < ↑(2*q : ℕ)) ↔ j < 2*q := WithTop.coe_lt_coe
    change (ω j).1 = if (j : WithTop ℕ) < ↑(2*q : ℕ) then alternatingArm j else i
    rw [if_congr hc rfl rfl]
    exact hω

theorem alternatingExperiment_nonempty (T : ℕ) : Nonempty (AlternatingExperiment T) :=
  ⟨commitAfterPairs T 0 0⟩

-- Stopping at the outset charges no exploration and fixes the commitment event exactly.
example (T : ℕ) (ω : Trajectory 2) : ω ∈ (commitAfterPairs T 0 1).earlyCommit 1 := by
  simp [AlternatingExperiment.earlyCommit, commitAfterPairs]

-- Horizon 3 cuts off a two-pair exploration before its fourth pull: there is no early commitment.
example (ω : Trajectory 2) : ω ∉ (commitAfterPairs 3 2 0).earlyCommit 0 := by
  simp [AlternatingExperiment.earlyCommit, commitAfterPairs]

end CSLibExtTest.MachineLearning.Bandit.GaussianCommitComparison
