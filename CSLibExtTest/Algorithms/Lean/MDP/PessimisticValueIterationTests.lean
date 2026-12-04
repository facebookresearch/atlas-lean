/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.PessimisticValueIteration
public import MathlibExt.Probability.ProbabilityMassFunction.Uniform
import Mathlib.Tactic.FinCases

/-!
# Tests for pessimistic value iteration

* A two-stage process on two states and two actions whose rewards and kernels depend on the
  stage: the action `true` moves from `false` to `true` at the first stage, and the second stage
  rewards the state `true`. The policy that always plays `true` has value `1` from `false`, the
  one that always plays `false` has value `0`, every policy has value at most `1`, and the
  suboptimality of the second policy from `false` is `1`.
* A run of pessimistic value iteration on one state, two actions and one stage, where the
  estimated backup favours `true` (`3 / 4` against `1 / 2`) but the penalty of `true` is `1 / 2`
  and that of `false` is `0`: the truncated penalized estimates are `1 / 4` and `1 / 2`, the run
  plays `false` and estimates the value `1 / 2`, and no run plays `true`.
* A dataset of one trajectory of one step from the state `false`, whose next state is drawn from
  the uniform law on `Bool`, is compliant with the process whose kernel is that uniform law; the
  same data with the next state always `true` are not. From `false`, the trajectory to `true` has
  the weight `1 / 2` under that process, and `isCompliant_behaviorLaw` makes two independent
  trajectories of the only behavior policy a compliant dataset.
* Penalties `0` for exact backups form a `1 / 2`-uncertainty quantifier but no
  `1`-uncertainty quantifier, and negative penalties form none.
-/

namespace Cslib.Algorithms.Lean.MarkovDecision.PessimisticValueIterationTest

open Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.Simplex
  MeasureTheory

/-! ### Values and suboptimality in a two-stage process -/

/-- At the first stage the reward is `0` and the action moves to the state it names; at the
second stage the reward is `1` in the state `true` and `0` in `false`, and the state stays. -/
noncomputable def twoStage : CountableEpisodicMDP Bool Bool 2 where
  reward h s _ := if h = 1 ∧ s = true then 1 else 0
  reward_mem_Icc h s a := by split_ifs <;> simp
  trans h s a := if h = 0 then PMF.pure a else PMF.pure s

/-- The policy that always plays the action `b`. -/
noncomputable def always (b : Bool) : Fin 2 → StochasticPolicy Bool Bool :=
  fun _ => StochasticPolicy.ofDet fun _ => b

theorem stochValue_twoStage_one (π : Fin 2 → StochasticPolicy Bool Bool) (s : Bool) :
    twoStage.stochValue π 1 s = if s then 1 else 0 := by
  rw [show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl, CountableEpisodicMDP.stochValue_castSucc]
  have hlast : (1 : Fin 2).succ = Fin.last 2 := rfl
  simp only [hlast, CountableEpisodicMDP.stochValue_last, qValue, MDP.ofPMF, twoStage,
    mul_zero, Finset.sum_const_zero, add_zero, StochasticPolicy.expect]
  have hsum := (π 1).sum_prob s
  rw [Fintype.sum_bool] at hsum
  cases s <;> simp [hsum]

theorem stochValue_twoStage_zero (π : Fin 2 → StochasticPolicy Bool Bool) :
    twoStage.stochValue π 0 false = (π 0).prob false true := by
  rw [show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl, CountableEpisodicMDP.stochValue_castSucc]
  have h1 : (0 : Fin 2).succ = 1 := rfl
  simp only [qValue, h1, stochValue_twoStage_one]
  simp [MDP.ofPMF, twoStage, StochasticPolicy.expect, PMF.pure_apply]

theorem stochValue_always_true : twoStage.stochValue (always true) 0 false = 1 := by
  classical
  rw [stochValue_twoStage_zero, always, StochasticPolicy.ofDet_prob]
  simp

theorem stochValue_always_false : twoStage.stochValue (always false) 0 false = 0 := by
  classical
  rw [stochValue_twoStage_zero, always, StochasticPolicy.ofDet_prob]
  simp

theorem stochValue_twoStage_le_one (π : Fin 2 → StochasticPolicy Bool Bool) :
    twoStage.stochValue π 0 false ≤ 1 := by
  rw [stochValue_twoStage_zero]
  have h := (π 0).sum_prob false
  rw [Fintype.sum_bool] at h
  linarith [(π 0).prob_nonneg false false]

theorem subOpt_always_false : twoStage.subOpt (always false) false = 1 := by
  have hbdd : BddAbove (Set.range fun π : Fin 2 → StochasticPolicy Bool Bool =>
      twoStage.stochValue π 0 false) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨π, rfl⟩
    exact stochValue_twoStage_le_one π
  have hsup : ⨆ π : Fin 2 → StochasticPolicy Bool Bool, twoStage.stochValue π 0 false = 1 :=
    le_antisymm (ciSup_le stochValue_twoStage_le_one)
      (stochValue_always_true ▸ le_ciSup hbdd (always true))
  rw [CountableEpisodicMDP.subOpt, hsup, stochValue_always_false, sub_zero]

/-- The optimal policy of `exists_stochValue_eq_iSup` has value `1` from `false`. -/
theorem optimal_twoStage :
    ∃ πstar : Fin 2 → StochasticPolicy Bool Bool, twoStage.stochValue πstar 0 false = 1 ∧
      ∀ π s, twoStage.subOpt π s = twoStage.stochValue πstar 0 s - twoStage.stochValue π 0 s := by
  obtain ⟨πstar, hle, -, -, hsub⟩ := twoStage.exists_stochValue_eq_iSup
  exact ⟨πstar, le_antisymm (stochValue_twoStage_le_one πstar)
    (stochValue_always_true ▸ hle (always true) 0 false), hsub⟩

/-! ### A run of pessimistic value iteration -/

/-- The estimated backup: `3 / 4` for `true` and `1 / 2` for `false`. -/
noncomputable def est : Fin 1 → (Unit → ℝ) → Unit → Bool → ℝ :=
  fun _ _ _ b => if b then 3 / 4 else 1 / 2

/-- The penalty: `1 / 2` for `true` and `0` for `false`. -/
noncomputable def pen : Fin 1 → (Unit → ℝ) → Unit → Bool → ℝ :=
  fun _ _ _ b => if b then 1 / 2 else 0

/-- The truncated penalized estimate: `1 / 4` for `true` and `1 / 2` for `false`. -/
noncomputable def qhat : Fin 1 → Unit → Bool → ℝ := fun _ _ b => if b then 1 / 4 else 1 / 2

/-- The estimates: `1 / 2` at the first stage and `0` after it. -/
noncomputable def vhat : Fin 2 → Unit → ℝ := fun h _ => if h = Fin.last 1 then 0 else 1 / 2

theorem qhat_eq (V : Fin 2 → Unit → ℝ) (h : Fin 1) (x : Unit) (b : Bool) :
    qhat h x b = max (min (est h (V h.succ) x b - pen h (V h.succ) x b) ((1 : ℝ) - (h : ℕ))) 0 := by
  fin_cases h
  cases b <;> norm_num [qhat, est, pen]

theorem expect_qhat (π : StochasticPolicy Unit Bool) (h : Fin 1) (x : Unit) :
    π.expect (fun p => qhat h p.1 p.2) x = π.prob x true / 4 + π.prob x false / 2 := by
  simp only [StochasticPolicy.expect, qhat, Fintype.sum_bool, ite_true, Bool.false_eq_true,
    ite_false]
  ring

/-- The run plays `false`, the action with the smaller penalty. -/
theorem isPessimisticValueIteration_false :
    IsPessimisticValueIteration est pen vhat qhat fun _ => StochasticPolicy.ofDet fun _ => false
    where
  value_last x := by simp [vhat]
  qfun_eq h x b := by
    rw [qhat_eq vhat h x b]
    norm_num
  expect_le h x π' := by
    classical
    rw [expect_qhat, expect_qhat, StochasticPolicy.ofDet_prob, StochasticPolicy.ofDet_prob]
    have hs := π'.sum_prob x
    rw [Fintype.sum_bool] at hs
    norm_num
    linarith [π'.prob_nonneg x true]
  value_castSucc h x := by
    classical
    obtain rfl : h = 0 := Subsingleton.elim _ _
    rw [expect_qhat, StochasticPolicy.ofDet_prob, StochasticPolicy.ofDet_prob]
    norm_num [vhat]

/-- No run plays `true`, the action the estimated backup favours. -/
theorem not_isPessimisticValueIteration_true (V : Fin 2 → Unit → ℝ) (Q : Fin 1 → Unit → Bool → ℝ) :
    ¬ IsPessimisticValueIteration est pen V Q fun _ => StochasticPolicy.ofDet fun _ => true := by
  classical
  intro hrun
  have hQ : Q = qhat := by
    funext h x b
    rw [hrun.qfun_eq h x b, qhat_eq V h x b]
    norm_num
  subst hQ
  have h := hrun.expect_le 0 () (StochasticPolicy.ofDet fun _ => false)
  rw [expect_qhat, expect_qhat, StochasticPolicy.ofDet_prob, StochasticPolicy.ofDet_prob,
    StochasticPolicy.ofDet_prob, StochasticPolicy.ofDet_prob] at h
  norm_num at h

/-- `exists_isPessimisticValueIteration` gives a run for these constructions. -/
example : ∃ (V : Fin 2 → Unit → ℝ) (Q : Fin 1 → Unit → Bool → ℝ) (g : Fin 1 → Unit → Bool),
    (∀ h x b, Q h x b ≤ Q h x (g h x)) ∧
      IsPessimisticValueIteration est pen V Q fun h => StochasticPolicy.ofDet (g h) :=
  exists_isPessimisticValueIteration est pen

/-! ### Compliance -/

/-- Reward `1 / 2` and the uniform kernel on `Bool`, at one stage with one action. -/
noncomputable def uniformStep : CountableEpisodicMDP Bool Unit 1 where
  reward _ _ _ := 1 / 2
  reward_mem_Icc _ _ _ := by norm_num
  trans _ _ _ := PMF.uniformFintype Bool

/-- One trajectory of one step: the state `false`, then the outcome `ω`. -/
def states : Fin 1 → Fin 2 → Bool → Bool := fun _ i ω => if i = 0 then false else ω

/-- The action. -/
def actions : Fin 1 → Fin 1 → Bool → Unit := fun _ _ _ => ()

/-- The reward `1 / 2`. -/
noncomputable def rewards : Fin 1 → Fin 1 → Bool → ℝ := fun _ _ _ => 1 / 2

-- The observations that the compliance condition conditions on are constant here.
theorem comap_observations :
    MeasurableSpace.comap
      (CountableEpisodicMDP.stepObservations states actions rewards (H := 1) 0 0) inferInstance =
      ⊥ := by
  have hconst : CountableEpisodicMDP.stepObservations states actions rewards (H := 1) 0 0 =
      fun _ => ((fun _ => (false, ())), fun j => absurd j.2 (Fin.not_lt_zero _)) := by
    funext ω
    refine Prod.ext (funext fun j => ?_) (funext fun j => absurd j.2 (Fin.not_lt_zero _))
    simp [CountableEpisodicMDP.stepObservations, states, actions]
  rw [hconst, MeasurableSpace.comap_const]

/-- With next states drawn from the uniform law, the dataset is compliant. -/
theorem isCompliant_uniform :
    uniformStep.IsCompliant (PMF.uniformFintype Bool).toMeasure states actions rewards := by
  intro h τ B hB
  obtain rfl : h = 0 := Subsingleton.elim _ _
  obtain rfl : τ = 0 := Subsingleton.elim _ _
  rw [comap_observations, condExp_bot]
  refine Filter.Eventually.of_forall fun ω => ?_
  have hset : {ω : Bool | (rewards 0 0 ω, states 0 (0 : Fin 1).succ ω) ∈ B} =
      Prod.mk (1 / 2 : ℝ) ⁻¹' B := by
    ext ω; simp [rewards, states]
  have hmeas : MeasurableSet (Prod.mk (1 / 2 : ℝ) ⁻¹' B) := measurable_prodMk_left hB
  dsimp only
  rw [hset, integral_indicator_one hmeas, Measure.real]
  simp only [uniformStep]
  rw [Measure.dirac_prod, Measure.map_apply measurable_prodMk_left hB]

/-- With the next state always `true`, the same data are not compliant. -/
theorem not_isCompliant_dirac :
    ¬ uniformStep.IsCompliant (Measure.dirac true) states actions rewards := by
  intro hc
  have hB : MeasurableSet (Set.univ ×ˢ {true} : Set (ℝ × Bool)) :=
    MeasurableSet.univ.prod (measurableSet_singleton true)
  have h := hc 0 0 _ hB
  rw [comap_observations, condExp_bot] at h
  have hset : {ω : Bool | (rewards 0 0 ω, states 0 (0 : Fin 1).succ ω) ∈
      (Set.univ ×ˢ {true} : Set (ℝ × Bool))} = {true} := by
    ext ω; simp [rewards, states]
  rw [hset, integral_indicator_one (measurableSet_singleton true)] at h
  have hκ : ((Measure.dirac (1 / 2 : ℝ)).prod (PMF.uniformFintype Bool).toMeasure
      (Set.univ ×ˢ {true})).toReal = 1 / 2 := by
    rw [Measure.prod_prod, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton true)]
    simp
  simp only [uniformStep, hκ] at h
  rw [Filter.EventuallyEq, ae_dirac_iff (measurableSet_eq_fun measurable_const measurable_const)]
    at h
  simp only [Measure.real, Measure.dirac_apply_of_mem (Set.mem_singleton true)] at h
  norm_num at h

/-- The point mass at `()`: the only stochastic policy on one action. -/
noncomputable def unitPolicy : Fin 1 → StochasticPolicy Bool Unit :=
  fun _ => StochasticPolicy.ofDet fun _ => ()

/-- The trajectory from `false` to `true` has weight `1 / 2` from the state `false`. -/
theorem behaviorWeight_false_true :
    uniformStep.behaviorWeight (PMF.pure false) unitPolicy (![false, true], ![()]) = 1 / 2 := by
  classical
  simp [CountableEpisodicMDP.behaviorWeight, unitPolicy, uniformStep,
    StochasticPolicy.ofDet_prob, PMF.uniformFintype_apply]

/-- Two independent trajectories of the behavior policy from `false` form a compliant dataset. -/
example : uniformStep.IsCompliant (uniformStep.behaviorLaw (PMF.pure false) unitPolicy 2).toMeasure
    (fun τ h ω => (ω τ).1 h) (fun τ h ω => (ω τ).2 h)
    (fun τ h ω => uniformStep.reward h ((ω τ).1 h.castSucc) ((ω τ).2 h)) :=
  uniformStep.isCompliant_behaviorLaw (PMF.pure false) unitPolicy 2

/-! ### Uncertainty quantifiers -/

/-- The exact backups `(𝔹_h V̂_{h+1})(x, a)` of the zero estimates of `uniformStep`. -/
noncomputable def exactBackup : Unit → Fin 1 → Bool → Unit → ℝ := fun _ h x a =>
  qValue (MDP.ofPMF (uniformStep.reward h) (uniformStep.trans h)) 1 (fun _ => 0) x a

theorem uncertaintyEvent_zero :
    uniformStep.uncertaintyEvent (fun _ _ _ => 0) exactBackup (fun _ _ _ _ => 0) = Set.univ := by
  ext ω
  simp [CountableEpisodicMDP.uncertaintyEvent, exactBackup]

/-- Penalties `0` for exact backups form a `1 / 2`-uncertainty quantifier. -/
theorem isUncertaintyQuantifier_half :
    uniformStep.IsUncertaintyQuantifier (Measure.dirac ()) (1 / 2) (fun _ _ _ => 0) exactBackup
      (fun _ _ _ _ => 0) := by
  refine ⟨by norm_num, ?_⟩
  rw [uncertaintyEvent_zero, measure_univ]
  exact ENNReal.ofReal_le_one.2 (by norm_num)

/-- `1` is not in `(0, 1)`. -/
theorem not_isUncertaintyQuantifier_one :
    ¬ uniformStep.IsUncertaintyQuantifier (Measure.dirac ()) 1 (fun _ _ _ => 0) exactBackup
      (fun _ _ _ _ => 0) := fun h => by
  simpa using h.1

/-- Negative penalties bound no error, so they form no uncertainty quantifier. -/
theorem not_isUncertaintyQuantifier_neg :
    ¬ uniformStep.IsUncertaintyQuantifier (Measure.dirac ()) (1 / 2) (fun _ _ _ => 0) exactBackup
      (fun _ _ _ _ => -1) := by
  rintro ⟨-, h⟩
  have hE : uniformStep.uncertaintyEvent (fun _ _ _ => 0) exactBackup (fun _ _ _ _ => -1) = ∅ := by
    ext ω
    simp only [CountableEpisodicMDP.uncertaintyEvent, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
      iff_false, not_forall, not_le]
    exact ⟨0, false, (), by linarith [abs_nonneg (exactBackup ω 0 false () -
      qValue (MDP.ofPMF (uniformStep.reward 0) (uniformStep.trans 0)) 1 (fun _ => 0) false ())]⟩
  rw [hE, measure_empty] at h
  norm_num at h

end Cslib.Algorithms.Lean.MarkovDecision.PessimisticValueIterationTest
