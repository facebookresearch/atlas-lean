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

* Values: a two-stage process on two states and two actions whose rewards and kernels depend on
  the stage: the action `true` moves from `false` to `true` at the first stage, and the second
  stage rewards the state `true`. The policy that always plays `true` has value `1` from `false`,
  the one that always plays `false` has value `0`, every policy has value at most `1`, and the
  suboptimality of the second policy from `false` is `1`. The sequence `false, true, true` has the
  weight `1` under the first policy from `false`, and the expected sum of the rewards along its
  trajectories from `false` is its value `1` (`stochValue_zero_eq_sum`). The deterministic Markov
  policy that always plays `true` has the value `1` (`stochValue_ofDet`), and the optimal value
  over the deterministic Markov policies is `1` (`iSup_stochValue_eq_optimalValue`).
* Runs of pessimistic value iteration:
  - on one state, two actions and one stage, where the estimated backup favours `true` (`3 / 4`
    against `1 / 2`) but the penalty of `true` is `1 / 2` and that of `false` is `0`: the truncated
    penalized estimates are `1 / 4` and `1 / 2`, the run plays `false` and estimates the value
    `1 / 2`, and no run plays `true`;
  - on one state, two actions and two stages, where the estimated backup adds to the next-stage
    estimate `3` (`true`, second stage), `1 / 2` (`true`, first stage) or `1 / 2` (`false`) and
    the penalty is `0` (`true`) or `5` (`false`): there is a run that always plays `true`, and
    every run has `Q̂_2 = (1, 0)`, `V̂_2 = 1`, `Q̂_1 = (3 / 2, 0)` and `V̂_1 = 3 / 2`, so the cap
    `H - h + 1`, the floor `0` and the next-stage estimate each matter.
* Compliance:
  - a dataset of one trajectory of one step from the state `false`, whose next state is drawn from
    the uniform law on `Bool`, is compliant with the process whose kernel is that uniform law; the
    same data with the next state always `true` are not;
  - two trajectories of one step, from `false` and from `true`, whose next states are both the
    outcome of a fair coin: the observations of the second trajectory hold the first state and
    action of each trajectory and the first trajectory's reward and next state, which the second
    next state copies, so the dataset is not compliant although each trajectory alone has the
    right law;
  - from `false`, the trajectory to `true` has the weight `1 / 2` under that process; under the law
    of two independent trajectories of the only behavior policy from `false`, two trajectories
    from `false` to `true` have probability `1 / 4`, an outcome whose second trajectory starts at
    `true` has probability `0`, and the two trajectories form a compliant dataset
    (`isCompliant_behaviorLaw`).
* Uncertainty quantifiers, with the estimate `i` at the stage `i` (`0` at the first stage and `1`
  after it): penalties `0` for the backups of the next-stage estimate form a `1 / 2`-uncertainty
  quantifier but no `1`-uncertainty quantifier, negative penalties form none, and the penalty
  `1 / 2` does not cover the backups of the current-stage estimate.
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

theorem iSup_stochValue_twoStage :
    ⨆ π : Fin 2 → StochasticPolicy Bool Bool, twoStage.stochValue π 0 false = 1 := by
  have hbdd : BddAbove (Set.range fun π : Fin 2 → StochasticPolicy Bool Bool =>
      twoStage.stochValue π 0 false) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨π, rfl⟩
    exact stochValue_twoStage_le_one π
  exact le_antisymm (ciSup_le stochValue_twoStage_le_one)
    (stochValue_always_true ▸ le_ciSup hbdd (always true))

theorem subOpt_always_false : twoStage.subOpt (always false) false = 1 := by
  rw [CountableEpisodicMDP.subOpt, iSup_stochValue_twoStage, stochValue_always_false, sub_zero]

/-- The deterministic Markov policy that always plays `true` has value `1` from `false`, the value
of its point masses. -/
theorem value_always_true : twoStage.value (fun _ _ => true) 0 false = 1 := by
  rw [← twoStage.stochValue_ofDet, ← stochValue_always_true]
  rfl

/-- The optimal value over the deterministic Markov policies is `1` from `false`, the supremum of
the values of the stochastic policies. -/
theorem optimalValue_twoStage : twoStage.optimalValue 0 false = 1 := by
  rw [← twoStage.iSup_stochValue_eq_optimalValue, iSup_stochValue_twoStage]

/-- The optimal policy of `exists_stochValue_eq_iSup` has value `1` from `false`. -/
theorem optimal_twoStage :
    ∃ πstar : Fin 2 → StochasticPolicy Bool Bool, twoStage.stochValue πstar 0 false = 1 ∧
      ∀ π s, twoStage.subOpt π s = twoStage.stochValue πstar 0 s - twoStage.stochValue π 0 s := by
  obtain ⟨πstar, hle, -, -, hsub⟩ := twoStage.exists_stochValue_eq_iSup
  exact ⟨πstar, le_antisymm (stochValue_twoStage_le_one πstar)
    (stochValue_always_true ▸ hle (always true) 0 false), hsub⟩

/-- The sequence `false, true, true` has the weight `1` under the policy that always plays `true`
from `false`. -/
theorem trajectoryWeight_always_true :
    twoStage.trajectoryWeight (PMF.pure false) (always true) (![false, true, true], ![true, true]) =
      1 := by
  classical
  simp [CountableEpisodicMDP.trajectoryWeight, always, twoStage, StochasticPolicy.ofDet_prob,
    Fin.prod_univ_two, PMF.pure_apply]

/-- The value `1` of always playing `true` from `false` is the expected sum of the rewards. -/
example : ∑ t, twoStage.trajectoryWeight (PMF.pure false) (always true) t *
    ∑ h, twoStage.reward h (t.1 h.castSucc) (t.2 h) = 1 := by
  rw [← CountableEpisodicMDP.stochValue_zero_eq_sum, stochValue_always_true]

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

/-! ### A run of pessimistic value iteration over two stages -/

/-- The estimated backup adds to the next-stage estimate `3` for `true` at the second stage, `1 / 2`
for `true` at the first stage, and `1 / 2` for `false`. -/
noncomputable def est2 : Fin 2 → (Unit → ℝ) → Unit → Bool → ℝ :=
  fun h f _ b => f () + if b then (if h = 0 then 1 / 2 else 3) else 1 / 2

/-- The penalty: `0` for `true` and `5` for `false`. -/
noncomputable def pen2 : Fin 2 → (Unit → ℝ) → Unit → Bool → ℝ :=
  fun _ _ _ b => if b then 0 else 5

-- The point mass at `true` maximizes the average of `Q(x, ·)` when `Q(x, true) = c ≥ 0` and
-- `Q(x, false) = 0`.
theorem expect_le_ofDet_true (π : StochasticPolicy Unit Bool) {Q : Unit × Bool → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (ht : Q ((), true) = c) (hf : Q ((), false) = 0) :
    π.expect Q () ≤ (StochasticPolicy.ofDet fun _ => true).expect Q () := by
  classical
  simp only [StochasticPolicy.expect, Fintype.sum_bool, StochasticPolicy.ofDet_prob, ht, hf,
    ite_true, Bool.false_eq_true, ite_false, one_mul, mul_zero, add_zero]
  have hs := π.sum_prob ()
  rw [Fintype.sum_bool] at hs
  exact mul_le_of_le_one_left hc (by linarith [π.prob_nonneg () false])

-- A policy that maximizes that average has average `c`.
theorem expect_eq_of_maximizes (π : StochasticPolicy Unit Bool) {Q : Unit × Bool → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (ht : Q ((), true) = c) (hf : Q ((), false) = 0)
    (hmax : (StochasticPolicy.ofDet fun _ => true).expect Q () ≤ π.expect Q ()) :
    π.expect Q () = c := by
  have hdet : (StochasticPolicy.ofDet fun _ => true).expect Q () = c := by
    classical
    simp [StochasticPolicy.expect, StochasticPolicy.ofDet_prob, ht]
  have hle := expect_le_ofDet_true π hc ht hf
  rw [hdet] at hle hmax
  exact le_antisymm hle hmax

/-- A run that always plays `true`: the estimates `3 / 2`, `1` and `0` at the three stages. -/
theorem isPessimisticValueIteration_two :
    IsPessimisticValueIteration est2 pen2 (fun i _ => ![3 / 2, 1, 0] i)
      (fun h _ b => if b then ![3 / 2, 1] h else 0)
      fun _ => StochasticPolicy.ofDet fun _ => true where
  value_last x := rfl
  qfun_eq h x b := by
    fin_cases h <;> cases b <;> norm_num [est2, pen2, min_def, max_def]
  expect_le h x π' := by
    fin_cases h
    · exact expect_le_ofDet_true π' (by norm_num : (0 : ℝ) ≤ 3 / 2) (by simp) (by simp)
    · exact expect_le_ofDet_true π' zero_le_one (by simp) (by simp)
  value_castSucc h x := by
    classical
    fin_cases h <;> simp [StochasticPolicy.expect, StochasticPolicy.ofDet_prob]

/-- Every run has `Q̂_2 = (1, 0)` and `V̂_2 = 1` at the second stage, and `Q̂_1 = (3 / 2, 0)` and
`V̂_1 = 3 / 2` at the first. The cap `1` cuts the penalized backup `3` of `true` at the second
stage, the floor raises those of `false`, `-9 / 2` and `-7 / 2`, to `0`, and the first stage adds
`1 / 2` to the second stage's estimate. Caps one larger would give `V̂_2 = 2` and `V̂_1 = 5 / 2`,
and the estimate of the current stage in place of the next would give `V̂_1 = 2`. -/
theorem value_of_isPessimisticValueIteration_two {V : Fin 3 → Unit → ℝ}
    {Q : Fin 2 → Unit → Bool → ℝ} {π : Fin 2 → StochasticPolicy Unit Bool}
    (hrun : IsPessimisticValueIteration est2 pen2 V Q π) :
    (Q 1 () true = 1 ∧ Q 1 () false = 0 ∧ V 1 () = 1) ∧
      (Q 0 () true = 3 / 2 ∧ Q 0 () false = 0 ∧ V 0 () = 3 / 2) := by
  have h2 : V 2 () = 0 := hrun.value_last ()
  have hQ1 : Q 1 () true = 1 ∧ Q 1 () false = 0 := by
    rw [hrun.qfun_eq, hrun.qfun_eq, show (1 : Fin 2).succ = 2 from rfl]
    norm_num [est2, pen2, h2, min_def, max_def]
  have h1 : V 1 () = 1 := by
    rw [show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl, hrun.value_castSucc]
    exact expect_eq_of_maximizes (π 1) zero_le_one hQ1.1 hQ1.2 (hrun.expect_le 1 () _)
  have hQ0 : Q 0 () true = 3 / 2 ∧ Q 0 () false = 0 := by
    rw [hrun.qfun_eq, hrun.qfun_eq, show (0 : Fin 2).succ = 1 from rfl]
    norm_num [est2, pen2, h1, min_def, max_def]
  refine ⟨⟨hQ1.1, hQ1.2, h1⟩, hQ0.1, hQ0.2, ?_⟩
  rw [show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl, hrun.value_castSucc]
  exact expect_eq_of_maximizes (π 0) (by norm_num) hQ0.1 hQ0.2 (hrun.expect_le 0 () _)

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

/-- Two trajectories of one step, from `false` and from `true`, whose next states are both the
outcome `ω`. -/
def copyStates : Fin 2 → Fin 2 → Bool → Bool := fun j i ω => if i = 0 then decide (j = 1) else ω

/-- The actions. -/
def copyActions : Fin 2 → Fin 1 → Bool → Unit := fun _ _ _ => ()

/-- The rewards `1 / 2`. -/
noncomputable def copyRewards : Fin 2 → Fin 1 → Bool → ℝ := fun _ _ _ => 1 / 2

/-- The observations of the second trajectory hold the first state and action of each trajectory,
`false` for the first and `true` for the second, and the first trajectory's reward and next
state. -/
theorem stepObservations_copy (ω : Bool) :
    (CountableEpisodicMDP.stepObservations copyStates copyActions copyRewards 0 1 ω).1
        ⟨0, by decide⟩ = (false, ()) ∧
      (CountableEpisodicMDP.stepObservations copyStates copyActions copyRewards 0 1 ω).1
        ⟨1, le_rfl⟩ = (true, ()) ∧
      (CountableEpisodicMDP.stepObservations copyStates copyActions copyRewards 0 1 ω).2
        ⟨0, by decide⟩ = (1 / 2, ω) := by
  simp [CountableEpisodicMDP.stepObservations, copyStates, copyActions, copyRewards]

/-- Each next state has the uniform law, but the second copies the first, which the condition of
the second trajectory conditions on: the dataset is not compliant. -/
theorem not_isCompliant_copy :
    ¬ uniformStep.IsCompliant (PMF.uniformFintype Bool).toMeasure copyStates copyActions
      copyRewards := by
  intro hc
  have hB : MeasurableSet (Set.univ ×ˢ {true} : Set (ℝ × Bool)) :=
    MeasurableSet.univ.prod (measurableSet_singleton true)
  have h := hc 0 1 _ hB
  have hset : {ω : Bool | (copyRewards 1 0 ω, copyStates 1 (0 : Fin 1).succ ω) ∈
      (Set.univ ×ˢ {true} : Set (ℝ × Bool))} = {true} := by
    ext ω; simp [copyRewards, copyStates]
  -- the indicator of the event is a function of the first trajectory's next state
  have hfun : ({true} : Set Bool).indicator (1 : Bool → ℝ) =
      (fun p : ({j : Fin 2 // j ≤ 1} → Bool × Unit) × ({j : Fin 2 // j < 1} → ℝ × Bool) =>
        ({true} : Set Bool).indicator (1 : Bool → ℝ) (p.2 ⟨0, by decide⟩).2) ∘
      CountableEpisodicMDP.stepObservations copyStates copyActions copyRewards 0 1 := by
    funext ω
    simp [CountableEpisodicMDP.stepObservations, copyStates]
  have hsm : StronglyMeasurable[MeasurableSpace.comap
      (CountableEpisodicMDP.stepObservations copyStates copyActions copyRewards 0 1)
        inferInstance] (({true} : Set Bool).indicator (1 : Bool → ℝ)) := by
    rw [hfun]
    exact (((Measurable.of_discrete (f := ({true} : Set Bool).indicator (1 : Bool → ℝ))).comp
      (measurable_snd.comp ((measurable_pi_apply _).comp measurable_snd))).comp
        (comap_measurable _)).stronglyMeasurable
  rw [hset, condExp_of_stronglyMeasurable (Measurable.of_discrete).comap_le hsm
    Integrable.of_finite] at h
  have hκ : ∀ ω, ((Measure.dirac (uniformStep.reward 0 (copyStates 1 (0 : Fin 1).castSucc ω)
      (copyActions 1 0 ω))).prod (uniformStep.trans 0 (copyStates 1 (0 : Fin 1).castSucc ω)
        (copyActions 1 0 ω)).toMeasure (Set.univ ×ˢ {true})).toReal = 1 / 2 := fun ω => by
    rw [Measure.prod_prod, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton true)]
    simp [uniformStep]
  simp only [hκ] at h
  -- the indicator is `1` at `true`, which has mass `1 / 2`, and the right side is `1 / 2`
  have hsub : ({true} : Set Bool) ⊆
      {ω | ¬ ({true} : Set Bool).indicator (1 : Bool → ℝ) ω = 1 / 2} := by
    intro ω hω
    rw [Set.mem_singleton_iff] at hω
    subst hω
    norm_num
  have h0 := measure_mono_null hsub (ae_iff.1 h)
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton true)] at h0
  simp at h0

/-- The point mass at `()`: the only stochastic policy on one action. -/
noncomputable def unitPolicy : Fin 1 → StochasticPolicy Bool Unit :=
  fun _ => StochasticPolicy.ofDet fun _ => ()

/-- The trajectory from `false` to `true` has weight `1 / 2` from the state `false`. -/
theorem trajectoryWeight_false_true :
    uniformStep.trajectoryWeight (PMF.pure false) unitPolicy (![false, true], ![()]) = 1 / 2 := by
  classical
  simp [CountableEpisodicMDP.trajectoryWeight, unitPolicy, uniformStep,
    StochasticPolicy.ofDet_prob, PMF.uniformFintype_apply]

/-- Under the law of two independent trajectories of the behavior policy from `false`, two
trajectories from `false` to `true` have probability `1 / 4`. -/
theorem behaviorLaw_false_true :
    uniformStep.behaviorLaw (PMF.pure false) unitPolicy 2 (fun _ => (![false, true], ![()])) =
      ENNReal.ofReal (1 / 4) := by
  classical
  simp only [CountableEpisodicMDP.behaviorLaw, PMF.ofFintype_apply, Fin.prod_univ_two,
    trajectoryWeight_false_true]
  norm_num

/-- An outcome whose second trajectory starts at `true` has probability `0`. -/
theorem behaviorLaw_start_true :
    uniformStep.behaviorLaw (PMF.pure false) unitPolicy 2
      ![(![false, true], ![()]), (![true, true], ![()])] = 0 := by
  classical
  simp [CountableEpisodicMDP.behaviorLaw, CountableEpisodicMDP.trajectoryWeight, Fin.prod_univ_two,
    PMF.pure_apply]

/-- Two independent trajectories of the behavior policy from `false` form a compliant dataset. -/
example : uniformStep.IsCompliant (uniformStep.behaviorLaw (PMF.pure false) unitPolicy 2).toMeasure
    (fun τ h ω => (ω τ).1 h) (fun τ h ω => (ω τ).2 h)
    (fun τ h ω => uniformStep.reward h ((ω τ).1 h.castSucc) ((ω τ).2 h)) :=
  uniformStep.isCompliant_behaviorLaw (PMF.pure false) unitPolicy 2

/-! ### Uncertainty quantifiers -/

/-- The estimates: `i` at the stage `i`, so `0` at the first stage and `1` after it. -/
noncomputable def stageEstimate : Unit → Fin 2 → Bool → ℝ := fun _ i _ => (i : ℕ)

-- The backup of a constant `c` for `uniformStep` is the reward `1 / 2` plus `c`.
theorem qValue_uniformStep_const (h : Fin 1) (c : ℝ) (x : Bool) (a : Unit) :
    qValue (MDP.ofPMF (uniformStep.reward h) (uniformStep.trans h)) 1 (fun _ => c) x a =
      1 / 2 + c := by
  have hP : ∑ y, (uniformStep.trans h x a y).toReal = 1 :=
    (isRowStochastic_ofPMF (uniformStep.trans h x)).2 a
  simp only [qValue, MDP.ofPMF, one_mul, ← Finset.sum_mul, hP]
  simp [uniformStep]

/-- The exact backups of the next-stage estimate `1`. -/
noncomputable def nextBackup : Unit → Fin 1 → Bool → Unit → ℝ := fun _ h x a =>
  qValue (MDP.ofPMF (uniformStep.reward h) (uniformStep.trans h)) 1 (fun _ => 1) x a

/-- The exact backups of the current-stage estimate `0`. -/
noncomputable def currentBackup : Unit → Fin 1 → Bool → Unit → ℝ := fun _ h x a =>
  qValue (MDP.ofPMF (uniformStep.reward h) (uniformStep.trans h)) 1 (fun _ => 0) x a

theorem stageEstimate_succ (ω : Unit) (h : Fin 1) : stageEstimate ω h.succ = fun _ => 1 := by
  funext y
  fin_cases h
  simp [stageEstimate]

theorem uncertaintyEvent_next :
    uniformStep.uncertaintyEvent stageEstimate nextBackup (fun _ _ _ _ => 0) = Set.univ := by
  ext ω
  simp [CountableEpisodicMDP.uncertaintyEvent, nextBackup, stageEstimate_succ]

/-- Penalties `0` for the exact backups of the next-stage estimate form a `1 / 2`-uncertainty
quantifier. -/
theorem isUncertaintyQuantifier_half :
    uniformStep.IsUncertaintyQuantifier (Measure.dirac ()) (1 / 2) stageEstimate nextBackup
      (fun _ _ _ _ => 0) := by
  refine ⟨by norm_num, ?_⟩
  rw [uncertaintyEvent_next, measure_univ]
  exact ENNReal.ofReal_le_one.2 (by norm_num)

/-- `1` is not in `(0, 1)`. -/
theorem not_isUncertaintyQuantifier_one :
    ¬ uniformStep.IsUncertaintyQuantifier (Measure.dirac ()) 1 stageEstimate nextBackup
      (fun _ _ _ _ => 0) := fun h => by
  simpa using h.1

/-- Negative penalties bound no error, so they form no uncertainty quantifier. -/
theorem not_isUncertaintyQuantifier_neg :
    ¬ uniformStep.IsUncertaintyQuantifier (Measure.dirac ()) (1 / 2) stageEstimate nextBackup
      (fun _ _ _ _ => -1) := by
  rintro ⟨-, h⟩
  have hE : uniformStep.uncertaintyEvent stageEstimate nextBackup (fun _ _ _ _ => -1) = ∅ := by
    ext ω
    simp only [CountableEpisodicMDP.uncertaintyEvent, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
      iff_false, not_forall, not_le]
    exact ⟨0, false, (), by linarith [abs_nonneg (nextBackup ω 0 false () -
      qValue (MDP.ofPMF (uniformStep.reward 0) (uniformStep.trans 0)) 1
        (stageEstimate ω (0 : Fin 1).succ) false ())]⟩
  rw [hE, measure_empty] at h
  norm_num at h

/-- The penalty `1 / 2` does not cover the backups of the current-stage estimate, which differ by
`1` from those of the next-stage estimate. -/
theorem uncertaintyEvent_current :
    uniformStep.uncertaintyEvent stageEstimate currentBackup (fun _ _ _ _ => 1 / 2) = ∅ := by
  ext ω
  simp only [CountableEpisodicMDP.uncertaintyEvent, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
    iff_false, not_forall, not_le]
  refine ⟨0, false, (), ?_⟩
  rw [stageEstimate_succ, currentBackup, qValue_uniformStep_const, qValue_uniformStep_const]
  norm_num

theorem not_isUncertaintyQuantifier_current :
    ¬ uniformStep.IsUncertaintyQuantifier (Measure.dirac ()) (1 / 2) stageEstimate currentBackup
      (fun _ _ _ _ => 1 / 2) := by
  rintro ⟨-, h⟩
  rw [uncertaintyEvent_current, measure_empty] at h
  norm_num at h

end Cslib.Algorithms.Lean.MarkovDecision.PessimisticValueIterationTest
