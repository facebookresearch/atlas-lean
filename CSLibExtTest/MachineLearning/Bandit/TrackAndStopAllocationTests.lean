/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.TrackAndStopAllocation

public section

open Filter Topology Cslib.MachineLearning.Bandit
open MathlibExt.InformationTheory (binaryRelativeEntropy)
open scoped ENNReal

namespace CSLibExtTest.MachineLearning.Bandit.TrackAndStopAllocationTests

-- A separated two-arm instance with success probabilities `3/4` and `1/4`.
private noncomputable def exampleInstance : BernoulliIdentificationInstance 2 where
  prob := ![⟨3/4, by constructor <;> norm_num⟩, ⟨1/4, by constructor <;> norm_num⟩]
  interior a := by fin_cases a <;> norm_num
  best := 0
  uniqueBest a h := by fin_cases a <;> norm_num at *

-- The three-arm Bernoulli instance `(0.5, 0.1, 0.02)`.
private noncomputable def threeArm : BernoulliIdentificationInstance 3 where
  prob := ![⟨1/2, by constructor <;> norm_num⟩, ⟨1/10, by constructor <;> norm_num⟩,
    ⟨1/50, by constructor <;> norm_num⟩]
  interior a := by fin_cases a <;> norm_num
  best := 0
  uniqueBest a h := by fin_cases a <;> norm_num at *

-- Equal sampling proportions on two arms.
private noncomputable def halfHalf : PMF (Fin 2) :=
  PMF.ofFintype (fun _ => 2⁻¹) (by rw [Fin.sum_univ_two, ENNReal.inv_two_add_inv_two])

-- `characteristicTime_eq_inv_iSup_allocationRate`: a finite characteristic time forces a
-- nonzero max–min value.
example : (⨆ w, exampleInstance.allocationRate w) ≠ 0 := by
  have h := exampleInstance.characteristicTime_ne_top
  rw [BernoulliIdentificationInstance.characteristicTime_eq_inv_iSup_allocationRate] at h
  exact ENNReal.inv_ne_top.1 h

-- `exists_allocationRate_eq_iSup`: the max–min of a three-arm instance is attained.
example : ∃ w : PMF (Fin 3), threeArm.allocationRate w = ⨆ v, threeArm.allocationRate v :=
  threeArm.exists_allocationRate_eq_iSup

-- `allocationRate_optimalAllocation`: uniform sampling is no better than the optimum.
example : exampleInstance.allocationRate halfHalf ≤
    exampleInstance.allocationRate exampleInstance.optimalAllocation := by
  rw [exampleInstance.allocationRate_optimalAllocation]
  exact le_iSup (fun w => exampleInstance.allocationRate w) _

-- `coe_pooledMean`: under uniform sampling the pooled success probability is `1/2`.
example : (exampleInstance.pooledMean halfHalf 1 : ℝ) = 1 / 2 := by
  rw [BernoulliIdentificationInstance.coe_pooledMean]
  simp [halfHalf, exampleInstance]
  norm_num

-- `allocationRate_eq_iInf_pooledMean`: with two arms the information rate is the single pooled
-- pair of the two arms.
example (w : PMF (Fin 2)) : exampleInstance.allocationRate w =
    w 0 * binaryRelativeEntropy (exampleInstance.prob 0) (exampleInstance.pooledMean w 1) +
      w 1 * binaryRelativeEntropy (exampleInstance.prob 1) (exampleInstance.pooledMean w 1) := by
  rw [BernoulliIdentificationInstance.allocationRate_eq_iInf_pooledMean]
  refine le_antisymm (iInf_le_of_le ⟨1, by decide⟩ le_rfl) (le_iInf fun ⟨a, ha⟩ => ?_)
  fin_cases a
  · exact absurd rfl ha
  · exact le_rfl

-- `eq_optimalAllocation` and `optimalAllocation_pos`: sampling only the best arm does not
-- attain the max–min.
example : exampleInstance.allocationRate (PMF.pure 0) ≠ ⨆ w, exampleInstance.allocationRate w := by
  intro h
  have h1 := exampleInstance.optimalAllocation_pos 1
  rw [← exampleInstance.eq_optimalAllocation h] at h1
  simp at h1

/-- **One-arm allocation check.** In a one-arm Bernoulli instance, every probability vector
on the arms equals the chosen optimal allocation. This tests the empty-alternative convention.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory (COLT 2016), PMLR 49:998–1027, equation (1)
(publisher-PDF p. 4); the paper does not state this one-arm test separately.
[publisher PDF](https://proceedings.mlr.press/v49/garivier16a.pdf). -/
theorem oneArm_eq_optimalAllocation (μ : BernoulliIdentificationInstance 1)
    (w : PMF (Fin 1)) : w = μ.optimalAllocation :=
  μ.eq_optimalAllocation (by
    have : IsEmpty {a : Fin 1 // a ≠ μ.best} := ⟨fun a => a.2 (Subsingleton.elim _ _)⟩
    have : Nonempty (PMF (Fin 1)) := ⟨w⟩
    simp only [μ.allocationRate_eq_iInf_pooledMean, iInf_of_empty, iSup_const])

-- A singleton reward model with success probability one third checks the named theorem.
example :
    let μ : BernoulliIdentificationInstance 1 :=
      ⟨fun _ ↦ ⟨1 / 3, by constructor <;> norm_num⟩, fun _ ↦ by norm_num, 0,
        fun a ha ↦ (ha (Subsingleton.elim a 0)).elim⟩
    PMF.pure (0 : Fin 1) = μ.optimalAllocation := by
  intro μ; exact oneArm_eq_optimalAllocation μ (PMF.pure 0)

-- `optimalAllocation_pos`: all three arms of the three-arm instance are sampled.
example (a : Fin 3) : 0 < threeArm.optimalAllocation a := threeArm.optimalAllocation_pos a

-- `pooled_optimalAllocation_eq_iSup`: at the optimum the pooled pairs of arms `1` and `2` with
-- the best arm carry the same information.
example : threeArm.optimalAllocation 0 *
      binaryRelativeEntropy (threeArm.prob 0) (threeArm.pooledMean threeArm.optimalAllocation 1) +
    threeArm.optimalAllocation 1 *
      binaryRelativeEntropy (threeArm.prob 1) (threeArm.pooledMean threeArm.optimalAllocation 1) =
    threeArm.optimalAllocation 0 *
      binaryRelativeEntropy (threeArm.prob 0) (threeArm.pooledMean threeArm.optimalAllocation 2) +
    threeArm.optimalAllocation 2 *
      binaryRelativeEntropy (threeArm.prob 2) (threeArm.pooledMean threeArm.optimalAllocation 2) :=
  (threeArm.pooled_optimalAllocation_eq_iSup (a := 1) (by decide)).trans
    (threeArm.pooled_optimalAllocation_eq_iSup (a := 2) (by decide)).symm

-- `characteristicTime_eq_inv_allocationRate_optimalAllocation`: a positive characteristic time
-- forces a finite optimal information rate.
example : exampleInstance.allocationRate exampleInstance.optimalAllocation ≠ ⊤ := by
  have h := exampleInstance.characteristicTime_pos
  rw [exampleInstance.characteristicTime_eq_inv_allocationRate_optimalAllocation] at h
  exact ENNReal.inv_pos.1 h

-- `characteristicTime_ne_top` and `characteristicTime_pos` for the three-arm instance.
example : 0 < threeArm.characteristicTime ∧ threeArm.characteristicTime ≠ ⊤ :=
  ⟨threeArm.characteristicTime_pos, threeArm.characteristicTime_ne_top⟩

-- `tendsto_optimalAllocation`: instances whose best-arm probability decreases to `1/2`.
private lemma moving_bounds (n : ℕ) : 1 / 2 ≤ 1 / 2 + 1 / 4 * (1 / ((n : ℝ) + 1)) ∧
    1 / 2 + 1 / 4 * (1 / ((n : ℝ) + 1)) ≤ 3 / 4 := by
  have h0 : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  constructor <;> nlinarith

private noncomputable def movingInstance (n : ℕ) : BernoulliIdentificationInstance 2 where
  prob := ![⟨1 / 2 + 1 / 4 * (1 / ((n : ℝ) + 1)), by
      constructor <;> linarith [(moving_bounds n).1, (moving_bounds n).2]⟩,
    ⟨1/4, by constructor <;> norm_num⟩]
  interior a := by
    fin_cases a
    · change (0 : ℝ) < 1 / 2 + 1 / 4 * (1 / ((n : ℝ) + 1)) ∧
        1 / 2 + 1 / 4 * (1 / ((n : ℝ) + 1)) < 1
      constructor <;> linarith [(moving_bounds n).1, (moving_bounds n).2]
    · norm_num
  best := 0
  uniqueBest a h := by
    fin_cases a
    · exact absurd rfl h
    · change (1 / 4 : ℝ) < 1 / 2 + 1 / 4 * (1 / ((n : ℝ) + 1))
      linarith [(moving_bounds n).1]

private noncomputable def limitInstance : BernoulliIdentificationInstance 2 where
  prob := ![⟨1/2, by constructor <;> norm_num⟩, ⟨1/4, by constructor <;> norm_num⟩]
  interior a := by fin_cases a <;> norm_num
  best := 0
  uniqueBest a h := by fin_cases a <;> norm_num at *

private theorem tendsto_prob_movingInstance :
    Tendsto (fun n => (movingInstance n).prob) atTop (𝓝 limitInstance.prob) := by
  refine tendsto_pi_nhds.2 fun a => tendsto_subtype_rng.2 ?_
  fin_cases a
  · have := (tendsto_const_nhds (x := (1 / 2 : ℝ))).add
      ((tendsto_const_nhds (x := (1 / 4 : ℝ))).mul tendsto_one_div_add_atTop_nhds_zero_nat)
    simpa [movingInstance, limitInstance] using this
  · simp [movingInstance, limitInstance]

example (a : Fin 2) : Tendsto (fun n => (movingInstance n).optimalAllocation a) atTop
    (𝓝 (limitInstance.optimalAllocation a)) :=
  BernoulliIdentificationInstance.tendsto_optimalAllocation tendsto_prob_movingInstance a

end CSLibExtTest.MachineLearning.Bandit.TrackAndStopAllocationTests
