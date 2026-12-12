/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.GaussianCommitComparison.AlternatingLowerBound

public section

open MeasureTheory ProbabilityTheory Filter Cslib.MachineLearning.Bandit
open Cslib.MachineLearning.Bandit.GaussianCommitComparison
open scoped ENNReal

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

/-- **Alternating experiments exist at every horizon.** For every horizon $T\in\mathbb N$ there
is an alternating explore-then-commit experiment with horizon $T$. -/
theorem alternatingExperiment_nonempty (T : ℕ) : Nonempty (AlternatingExperiment T) :=
  ⟨commitAfterPairs T 0 0⟩

-- Stopping at the outset charges no exploration and fixes the commitment event exactly.
example (T : ℕ) (ω : Trajectory 2) : ω ∈ (commitAfterPairs T 0 1).earlyCommit 1 := by
  simp [AlternatingExperiment.earlyCommit, commitAfterPairs]

-- Horizon 3 cuts off a two-pair exploration before its fourth pull: there is no early commitment.
example (ω : Trajectory 2) : ω ∉ (commitAfterPairs 3 2 0).earlyCommit 0 := by
  simp [AlternatingExperiment.earlyCommit, commitAfterPairs]

/-! ### Source quantities: the Gaussian bandit and the alternating arm -/

-- Arms are counted from zero: arm 1 of the means `![0, 1]` is the Gaussian law of mean 1.
example : (gaussianArms ![0, 1]).law 1 = gaussianReal 1 1 := by
  simp [gaussianArms]

example : (gaussianArms ![0, 1]).mean 1 = 1 := by
  have h : (gaussianArms ![0, 1]).mean 1 = ![(0 : ℝ), 1] 1 := integral_id_gaussianReal
  simpa using h

-- Round 0 gets arm 0, and the arms alternate from there, odd rounds included.
example : alternatingArm 0 = 0 ∧ alternatingArm 1 = 1 ∧ alternatingArm 6 = 0 ∧
    alternatingArm 7 = 1 := by
  simp [alternatingArm]

-- Under the fixture that explores one pair and commits to arm 1, round 0 pulls arm 0, round 1
-- pulls arm 1, and the first committed round 2 pulls the decision arm 1, for every mean vector.
example (μ : Fin 2 → ℝ) :
    ∀ᵐ ω ∂trajectoryLaw (gaussianArms μ) (commitAfterPairs 9 1 1).policy,
      (ω 0).1 = 0 ∧ (ω 1).1 = 1 ∧ (ω 2).1 = 1 := by
  filter_upwards [(commitAfterPairs 9 1 1).follows μ] with ω hw
  refine ⟨?_, ?_, ?_⟩
  · simpa [commitAfterPairs, alternatingArm] using hw 0 (by norm_num)
  · simpa [commitAfterPairs, alternatingArm] using hw 1 (by norm_num)
  · simpa [commitAfterPairs, alternatingArm] using hw 2 (by norm_num)

/-! ### The auxiliary cutoff `capStop` on early, late and odd cases -/

-- Early: one pair at horizon 9 stops at 2, before the cutoff 2⌊9/4⌋ = 4.
example (ω : Trajectory 2) : (commitAfterPairs 9 1 0).capStop ω = ((2 : ℕ) : WithTop ℕ) :=
  min_eq_left (WithTop.coe_le_coe.mpr (by norm_num))

-- Late: three pairs at horizon 9 stop at 6, so the cutoff 4 binds.
example (ω : Trajectory 2) : (commitAfterPairs 9 3 0).capStop ω = ((4 : ℕ) : WithTop ℕ) :=
  min_eq_right (WithTop.coe_le_coe.mpr (by norm_num))

-- Odd horizon 3: the cutoff is 2⌊3/4⌋ = 0, and the capped time charges no pull.
example (ω : Trajectory 2) (j : Fin 2) :
    stoppedPullCount (commitAfterPairs 3 2 0).capStop j ω = 0 := by
  have h : (commitAfterPairs 3 2 0).capStop ω = ((0 : ℕ) : WithTop ℕ) := by
    simp [AlternatingExperiment.capStop, commitAfterPairs]
  rw [stoppedPullCount_of_eq h]
  simp [pullCount]

/-! ### The stopped change of measure at the capped time, on the fixture -/

-- The capped time is a stopping time and early commitment is observable there, so the
-- bounded stopped change of measure applies to the fixture's early-commitment event.
example (μ μ' : Fin 2 → ℝ) :
    MathlibExt.InformationTheory.binaryRelativeEntropy
      ⟨(trajectoryLaw (gaussianArms μ) (commitAfterPairs 9 1 0).policy).real
        ((commitAfterPairs 9 1 0).earlyCommit 0), by simp⟩
      ⟨(trajectoryLaw (gaussianArms μ') (commitAfterPairs 9 1 0).policy).real
        ((commitAfterPairs 9 1 0).earlyCommit 0), by simp⟩ ≤
      ∑ a, (∫⁻ ω, stoppedPullCount (commitAfterPairs 9 1 0).capStop a ω
          ∂trajectoryLaw (gaussianArms μ) (commitAfterPairs 9 1 0).policy) *
        InformationTheory.klDiv ((gaussianArms μ).law a) ((gaussianArms μ').law a) :=
  binaryRelativeEntropy_le_stoppedPullCount_of_bounded _ _ _
    (commitAfterPairs 9 1 0).isStopping_capStop (n := 2 * (9 / 4)) (fun _ ↦ min_le_right _ _)
    ((commitAfterPairs 9 1 0).measurable_earlyCommit 0)

/-! ### Forced pulls on early, late and odd cases -/

-- Early commitment to arm 1 after one pair at horizon 9: arm 1 has at least ⌊9/4⌋ = 2 pulls.
example : ∀ᵐ ω ∂trajectoryLaw (gaussianArms ![0, 1]) (commitAfterPairs 9 1 1).policy,
    2 ≤ pullCount 1 (Trajectory.prefix 9 ω) := by
  filter_upwards [(commitAfterPairs 9 1 1).le_total_of_early ![0, 1] 1] with ω h
  exact h ⟨rfl, WithTop.coe_le_coe.mpr (by norm_num)⟩

-- Late commitment to arm 0 after three pairs at horizon 9 is not early, and the other arm 1
-- has at least ⌊9/4⌋ = 2 pulls.
example : ∀ᵐ ω ∂trajectoryLaw (gaussianArms ![0, 1]) (commitAfterPairs 9 3 0).policy,
    2 ≤ pullCount 1 (Trajectory.prefix 9 ω) := by
  filter_upwards [(commitAfterPairs 9 3 0).le_total_of_not_early ![0, 1] (a := 1) (i := 0)
    (by decide)] with ω h
  exact h fun hE ↦ absurd (WithTop.coe_le_coe.mp hE.2) (by norm_num)

-- Odd horizon 7 with two pairs: the stop 4 exceeds the cutoff 2⌊7/4⌋ = 2, and arm 1 has at least
-- ⌊7/4⌋ = 1 pull.
example : ∀ᵐ ω ∂trajectoryLaw (gaussianArms ![0, 1]) (commitAfterPairs 7 2 0).policy,
    1 ≤ pullCount 1 (Trajectory.prefix 7 ω) := by
  filter_upwards [(commitAfterPairs 7 2 0).le_total_of_not_early ![0, 1] (a := 1) (i := 0)
    (by decide)] with ω h
  exact h fun hE ↦ absurd (WithTop.coe_le_coe.mp hE.2) (by norm_num)

-- Positive stopped pulls: one pair at horizon 9 charges arm 1 exactly once by the capped time 2,
-- and that count is at most the full-horizon count of arm 0.
example : ∀ᵐ ω ∂trajectoryLaw (gaussianArms ![0, 1]) (commitAfterPairs 9 1 0).policy,
    stoppedPullCount (commitAfterPairs 9 1 0).capStop 1 ω = 1 ∧
      stoppedPullCount (commitAfterPairs 9 1 0).capStop 1 ω ≤
        (pullCount 0 (Trajectory.prefix 9 ω) : ℝ≥0∞) := by
  filter_upwards [(commitAfterPairs 9 1 0).follows ![0, 1],
    (commitAfterPairs 9 1 0).stoppedPullCount_cap_le ![0, 1] 0 1] with ω hw hle
  refine ⟨?_, hle⟩
  have hcap : (commitAfterPairs 9 1 0).capStop ω = ((2 : ℕ) : WithTop ℕ) :=
    min_eq_left (WithTop.coe_le_coe.mpr (by norm_num))
  have h0 : (ω 0).1 = 0 := by simpa [commitAfterPairs, alternatingArm] using hw 0 (by norm_num)
  have h1 : (ω 1).1 = 1 := by simpa [commitAfterPairs, alternatingArm] using hw 1 (by norm_num)
  rw [stoppedPullCount_of_eq hcap, pullCount_eq_sum, Fin.sum_univ_two]
  simp [Trajectory.prefix, h0, h1]

/-! ### The regret floor, conditionally on an assumed efficient family -/

-- Conditional test only: uniform efficiency is assumed, not proved. This file constructs no
-- uniformly efficient family and proves no existence; any assumed efficient family satisfies the
-- hypothesis at the mean vector `![0, 1]` and the exponent `1 / 2`.
example (X : ∀ T, AlternatingExperiment T) (hX : UniformlyEfficient X) :
    (fun T ↦ regret (gaussianArms ![0, 1]) (X T).policy T) =o[atTop]
      fun T ↦ (T : ℝ) ^ (1 / 2 : ℝ) :=
  hX ![0, 1] (1 / 2) (by norm_num)

-- Conditional test only, as above: for means 0 and 1 (gap 1), any assumed uniformly efficient
-- family has lower limit of regret over log T at least 4; no such family is constructed here.
example (X : ∀ T, AlternatingExperiment T) (hX : UniformlyEfficient X) :
    ENNReal.ofReal 4 ≤ liminf
      (fun T ↦ ENNReal.ofReal (regret (gaussianArms ![0, 1]) (X T).policy T / Real.log T))
      atTop := by
  have h := le_liminf_regret_alternatingCommit_div_log X hX ![0, 1] (by simp)
  simpa using h

end CSLibExtTest.MachineLearning.Bandit.GaussianCommitComparison
