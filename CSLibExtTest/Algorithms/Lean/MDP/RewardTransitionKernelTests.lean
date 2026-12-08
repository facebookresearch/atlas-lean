/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.RewardTransitionKernel
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.NormNum

/-! # Tests for reward–transition kernels -/

open Cslib.Algorithms.Lean.MarkovDecision MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace CSLibExtTest.Algorithms.Lean.MDP.RewardTransitionKernel

private theorem half_add_half_univ {Ω : Type*} [MeasurableSpace Ω] (ω₁ ω₂ : Ω) :
    ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac ω₁ + Measure.dirac ω₂)) univ = 1 := by
  rw [smul_apply, smul_eq_mul, FunLike.coe_add, Pi.add_apply, measure_univ, measure_univ,
    one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

/-! ### A joint kernel whose reward depends on the next state -/

-- From either state, with probability one half each, the reward is `0` and the next state
-- `false`, or the reward is `1` and the next state `true`.
private noncomputable def joint : RewardTransitionKernel Bool Unit where
  law _ _ := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac ((0 : ℝ), false) + Measure.dirac ((1 : ℝ), true))
  isProbabilityMeasure_law _ _ := ⟨half_add_half_univ _ _⟩

private theorem joint_transitionProb (x : Bool) (x' : Bool) :
    joint.transitionProb x () x' = 1 / 2 := by
  rw [RewardTransitionKernel.transitionProb_eq, measureReal_def]
  have hs : MeasurableSet (Prod.snd ⁻¹' ({x'} : Set Bool) : Set (ℝ × Bool)) :=
    measurable_snd (measurableSet_singleton x')
  cases x' <;>
    simp [joint, Measure.dirac_apply' _ hs, ENNReal.toReal_inv]

-- Both next states are reached, with probability one half.
example : joint.transitionProb true () false = 1 / 2 ∧ joint.transitionProb true () true = 1 / 2 :=
  ⟨joint_transitionProb _ _, joint_transitionProb _ _⟩

-- On `Bool`, whose singletons are measurable, the masses `P(x' | x, a)` are transition
-- probabilities: they form a stochastic MDP, whatever the reward function.
example : ({ reward := fun _ _ ↦ 0, prob := joint.transitionProb } : MDP Bool Unit ℝ).Stochastic :=
  joint.transitionProb_stochastic _

-- With the discrete σ-algebras on `Bool` and `Unit`, the kernel is a Markov kernel of Mathlib.
example : IsMarkovKernel joint.toKernel := inferInstance

example : joint.toKernel (true, ()) = joint.law true () := joint.toKernel_apply _

-- The reward measure at a next state is the slice `p(B × {x'} | x, a)`.
example (B : Set ℝ) (hB : MeasurableSet B) :
    joint.rewardMeasure false () true B = joint.law false () (B ×ˢ {true}) :=
  joint.rewardMeasure_apply _ _ _ hB

private theorem joint_rewardMeasure_real_zero (x' : Bool) :
    (joint.rewardMeasure false () x').real {0} = if x' then 0 else 1 / 2 := by
  rw [measureReal_def, RewardTransitionKernel.rewardMeasure_apply _ _ _ _
    (measurableSet_singleton 0)]
  cases x' <;> simp [joint, ENNReal.toReal_inv]

-- The conditional reward law given `false` puts mass `1` on the reward `0`; given `true`, none.
example : (joint.condRewardLaw false () false).real {0} = 1 ∧
    (joint.condRewardLaw false () true).real {0} = 0 := by
  simp only [RewardTransitionKernel.condRewardLaw_real_apply, joint_rewardMeasure_real_zero,
    joint_transitionProb]
  norm_num

-- So the reward law depends on the next state, and the kernel is not a product kernel.
example (ν : Measure ℝ) : joint.law false () ≠ ν.prod (joint.law false ()).snd := by
  refine joint.law_ne_prod_of_condRewardLaw_ne (x₁ := false) (x₂ := true)
    (by rw [joint_transitionProb]; norm_num) (by rw [joint_transitionProb]; norm_num) ?_ ν
  intro h
  have h0 := congrArg (fun μ : Measure ℝ ↦ μ.real {0}) h
  simp only [RewardTransitionKernel.condRewardLaw_real_apply, joint_rewardMeasure_real_zero,
    joint_transitionProb] at h0
  norm_num at h0

-- The conditional reward laws at reachable next states are probability measures.
example : IsProbabilityMeasure (joint.condRewardLaw true () false) :=
  joint.isProbabilityMeasure_condRewardLaw (by rw [joint_transitionProb]; norm_num)

-- They are Mathlib's regular conditional distribution of the reward given the next state.
example : joint.condRewardLaw true () true =
    condDistrib Prod.fst Prod.snd (joint.law true ()) true :=
  joint.condRewardLaw_eq_condDistrib (by rw [joint_transitionProb]; norm_num)

private theorem integrable_zero_false :
    Integrable (fun z : ℝ × Bool ↦ z.1) (Measure.dirac ((0 : ℝ), false)) :=
  integrable_dirac (by simp)

private theorem integrable_one_true :
    Integrable (fun z : ℝ × Bool ↦ z.1) (Measure.dirac ((1 : ℝ), true)) :=
  integrable_dirac (by simp)

-- The mean reward is the signed integral `½ · 0 + ½ · 1`.
example : joint.meanReward false () = 1 / 2 := by
  change ∫ z, z.1 ∂((2 : ℝ≥0∞)⁻¹ •
    (Measure.dirac ((0 : ℝ), false) + Measure.dirac ((1 : ℝ), true))) = 1 / 2
  rw [integral_smul_measure, integral_add_measure integrable_zero_false integrable_one_true,
    integral_dirac, integral_dirac]
  norm_num [ENNReal.toReal_inv]

-- Bounded rewards have a finite first moment, so the mean reward is an integral of an
-- integrable function.
example : joint.rewardMoment 1 < ∞ :=
  joint.rewardMoment_one_lt_top_iff.2 fun _ _ ↦
    (integrable_zero_false.add_measure integrable_one_true).smul_measure (by simp)

-- The moments increase with the order: `M_1 ≤ M_2`.
example : joint.rewardMoment 1 ≤ joint.rewardMoment 2 :=
  joint.rewardMoment_one_le (by norm_num)

-- The supremum defining the moment is attained at some pair.
example : ∃ x a, joint.rewardMoment 3 = eLpNorm' (fun z : ℝ × Bool ↦ z.1) 3 (joint.law x a) :=
  joint.exists_rewardMoment_eq 3

/-! ### A kernel with an unreachable next state -/

-- The reward is `5` and the next state is `true`.
private noncomputable def toTrue : RewardTransitionKernel Bool Unit where
  law _ _ := Measure.dirac ((5 : ℝ), true)
  isProbabilityMeasure_law _ _ := inferInstance

private theorem toTrue_transitionProb_false : toTrue.transitionProb true () false = 0 := by
  rw [RewardTransitionKernel.transitionProb_eq, measureReal_def]
  change (Measure.dirac ((5 : ℝ), true) (Prod.snd ⁻¹' {false})).toReal = 0
  rw [Measure.dirac_apply' _ (measurable_snd (measurableSet_singleton false))]
  simp

-- The unreachable next state `false` has the zero measure as conditional reward law.
example : toTrue.condRewardLaw true () false = 0 :=
  toTrue.condRewardLaw_eq_zero toTrue_transitionProb_false

-- A constant reward `5` has every moment `M_q = 5`, `q > 0`.
example {q : ℝ} (hq : 0 < q) : toTrue.rewardMoment q = 5 := by
  have h (x : Bool) (a : Unit) :
      eLpNorm' (fun z : ℝ × Bool ↦ z.1) q (toTrue.law x a) = 5 := by
    change eLpNorm' (fun z : ℝ × Bool ↦ z.1) q (Measure.dirac ((5 : ℝ), true)) = 5
    rw [eLpNorm', lintegral_dirac, ← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one,
      Real.eNorm_eq_ofReal (by norm_num : (0 : ℝ) ≤ 5)]
    exact ENNReal.ofReal_ofNat 5
  simp only [RewardTransitionKernel.rewardMoment, h, iSup_const]

/-! ### Product kernels -/

-- The reward has law `ν` whatever the next state, which is `false` or `true` with probability one
-- half each.
private noncomputable def prodKernel (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    RewardTransitionKernel Bool Unit where
  law _ _ := ν.prod ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true))
  isProbabilityMeasure_law _ _ := by
    have : IsProbabilityMeasure ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true)) :=
      ⟨half_add_half_univ _ _⟩
    infer_instance

-- A product kernel is the product of its reward law and its next-state law, so its conditional
-- reward laws at reachable next states are the reward law.
example (ν : Measure ℝ) [IsProbabilityMeasure ν] (x' : Bool)
    (hx' : (prodKernel ν).transitionProb true () x' ≠ 0) :
    (prodKernel ν).condRewardLaw true () x' = ν := by
  have : IsProbabilityMeasure ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true)) :=
    ⟨half_add_half_univ _ _⟩
  refine ((prodKernel ν).law_eq_prod_iff true () ν).1 ?_ x' hx'
  simp only [prodKernel, Measure.snd_prod]

-- In a product kernel the reward is independent of the next state.
example (ν : Measure ℝ) [IsProbabilityMeasure ν] (x' : Bool)
    (hx' : (prodKernel ν).transitionProb true () x' ≠ 0) :
    (prodKernel ν).condRewardLaw true () x' = ((prodKernel ν).law true ()).fst := by
  have : IsProbabilityMeasure ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true)) :=
    ⟨half_add_half_univ _ _⟩
  refine ((prodKernel ν).indepFun_fst_snd_iff true ()).1 ?_ x' hx'
  exact indepFun_prod (X := id) (Y := id) measurable_id measurable_id

/-! ### Cauchy rewards -/

-- The reward is standard Cauchy and the next state is `true`.
private noncomputable def cauchyKernel : RewardTransitionKernel Bool Unit where
  law _ _ := (cauchyMeasure 0 1).prod (Measure.dirac true)
  isProbabilityMeasure_law _ _ := inferInstance

-- Cauchy rewards make the first moment infinite and the reward non-integrable, and the mean
-- reward is the Bochner integral's default value `0`.
example : cauchyKernel.rewardMoment 1 = ∞ ∧
    ¬ Integrable (fun z : ℝ × Bool ↦ z.1) (cauchyKernel.law true ()) ∧
      cauchyKernel.meanReward true () = 0 :=
  cauchyKernel.rewardMoment_one_eq_top_of_fst_eq_cauchyMeasure one_ne_zero Measure.fst_prod

-- The same holds for every location and positive scale.
example (x₀ : ℝ) (s : ℝ≥0) (hs : s ≠ 0) (κ : RewardTransitionKernel Bool Unit)
    (h : (κ.law false ()).fst = cauchyMeasure x₀ s) : κ.meanReward false () = 0 :=
  (κ.rewardMoment_one_eq_top_of_fst_eq_cauchyMeasure hs h).2.2

/-! ### Without measurable singletons -/

-- Two states carrying the trivial σ-algebra, so that neither singleton is measurable.
private inductive Coarse
  | up
  | down

private instance : MeasurableSpace Coarse := ⊥

-- The reward is `0` and the next state is `up`.
private noncomputable def coarse : RewardTransitionKernel Coarse Unit where
  law _ _ := Measure.dirac ((0 : ℝ), Coarse.up)
  isProbabilityMeasure_law _ _ := inferInstance

-- Every measurable subset of `ℝ × Coarse` is `B × Coarse` for a Borel set `B`, so for every kernel
-- on `Coarse` each set `ℝ × {x'}` has outer mass `1`.
private theorem coarse_transitionProb (κ : RewardTransitionKernel Coarse Unit) (x x' : Coarse) :
    κ.transitionProb x () x' = 1 := by
  rw [RewardTransitionKernel.transitionProb_eq, measureReal_def]
  obtain ⟨t, hst, ht, hμ⟩ := exists_measurable_superset (κ.law x ()) (Prod.snd ⁻¹' {x'})
  have hprod : (Prod.instMeasurableSpace : MeasurableSpace (ℝ × Coarse)) =
      MeasurableSpace.comap Prod.fst Real.measurableSpace := by
    change Real.measurableSpace.comap Prod.fst ⊔ (⊥ : MeasurableSpace Coarse).comap Prod.snd = _
    rw [MeasurableSpace.comap_bot, sup_bot_eq]
  have ht' : MeasurableSet[MeasurableSpace.comap Prod.fst Real.measurableSpace] t := hprod ▸ ht
  obtain ⟨B, -, rfl⟩ := ht'
  have hB : B = univ :=
    eq_univ_of_forall fun r ↦ hst (show (r, x').2 ∈ ({x'} : Set Coarse) from rfl)
  rw [← hμ, hB, preimage_univ, measure_univ, ENNReal.toReal_one]

-- So the two next states both have mass `1` under one probability measure: without measurable
-- singletons the masses `P(x' | x, a)` are no probabilities of next states, which is why
-- `transitionProb_stochastic` assumes `MeasurableSingletonClass`.
example : Coarse.up ≠ Coarse.down ∧ coarse.transitionProb Coarse.up () Coarse.up = 1 ∧
    coarse.transitionProb Coarse.up () Coarse.down = 1 :=
  ⟨Coarse.noConfusion, coarse_transitionProb _ _ _, coarse_transitionProb _ _ _⟩

end CSLibExtTest.Algorithms.Lean.MDP.RewardTransitionKernel
