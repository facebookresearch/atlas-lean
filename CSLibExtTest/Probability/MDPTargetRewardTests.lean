/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Probability.MDPTargetReward
import Cslib.Probability.PMF
import Mathlib.Tactic.NormNum

namespace Cslib.Algorithms.Lean.MarkovDecision.Tests

open scoped BigOperators ENNReal

private def target : Set Bool := {true}

private theorem target_nonempty : target.Nonempty := ⟨true, rfl⟩

@[simp] private theorem mem_target (s : Bool) : s ∈ target ↔ s = true := Iff.rfl

-- Action `true` hits the target from either state. At `false`, action `false`
-- is either disabled or a self-loop. The target has infinite reward.
private noncomputable def row (allowLoop s a : Bool) : Bool → ℝ≥0∞ :=
  if s || a then ⇑(PMF.pure true) else if allowLoop then ⇑(PMF.pure false) else 0

private noncomputable def twoState (allowLoop : Bool) (r : ℝ≥0∞) : StateRewardMDP Bool Bool where
  prob := row allowLoop
  reward := fun s _ => if s then ∞ else r
  initialState := false
  reward_independent := fun _ _ _ => rfl
  prob_zero_or_pmf := by
    intro s a
    unfold row
    split
    · exact Or.inr ⟨_, rfl⟩
    · split
      · exact Or.inr ⟨_, rfl⟩
      · exact Or.inl rfl
  exists_enabled := fun s => ⟨true, PMF.pure true, by simp [row]⟩

private noncomputable def hitNow (allowLoop : Bool) (r : ℝ≥0∞) :
    (twoState allowLoop r).Scheduler :=
  fun _ _ => ⟨true, PMF.pure true, by simp [twoState, row]⟩

private noncomputable def loop (r : ℝ≥0∞) : (twoState true r).Scheduler :=
  fun n h => ⟨false, PMF.pure (h (Fin.last n)), by cases h (Fin.last n) <;> rfl⟩

private def atTarget : FirstHitPath true target where
  length := 0
  states := fun _ => true
  start_eq := rfl
  last_mem := rfl
  before_notMem := Fin.elim0

private def oneStep : FirstHitPath false target where
  length := 1
  states := ![false, true]
  start_eq := rfl
  last_mem := rfl
  before_notMem := by
    intro i
    rw [Subsingleton.elim i 0]
    simp [mem_target]

private theorem eq_atTarget (p : FirstHitPath true target) : p = atTarget := by
  obtain ⟨n, states, start, _, before⟩ := p
  cases n with
  | zero =>
    have hs : states = fun _ => true := by
      funext i
      change Fin 1 at i
      rw [Subsingleton.elim i 0]
      exact start
    subst states
    rfl
  | succ n => exact (before 0 (by simpa using start)).elim

private theorem eq_oneStep_of_length (p : FirstHitPath false target) (hp : p.length = 1) :
    p = oneStep := by
  obtain ⟨n, states, start, last, _⟩ := p
  change n = 1 at hp
  subst n
  have hs : states = ![false, true] := by
    funext i
    refine Fin.cases start (fun j => ?_) i
    rw [Subsingleton.elim j 0]
    exact (mem_target _).mp last
  subst states
  rfl

private theorem first_action_eq_true {r : ℝ≥0∞} (σ : (twoState false r).Scheduler)
    {n : ℕ} (h : Fin (n + 1) → Bool) (hh : h (Fin.last n) = false) : (σ n h).val = true := by
  cases ha : (σ n h).val with
  | true => rfl
  | false =>
    obtain ⟨μ, hμ⟩ := (σ n h).property
    have hzero : (0 : Bool → ℝ≥0∞) = ⇑μ := by
      simpa [twoState, row, hh, ha] using hμ
    have hsum := congrArg (fun f : Bool → ℝ≥0∞ => ∑' s, f s) hzero
    change (∑' _ : Bool, (0 : ℝ≥0∞)) = ∑' s, μ s at hsum
    rw [PMF.tsum_coe] at hsum
    simp at hsum

private theorem oneStep_weight {r : ℝ≥0∞} (σ : (twoState false r).Scheduler) :
    oneStep.weight (twoState false r) σ = 1 := by
  unfold FirstHitPath.weight
  change (∏ i : Fin 1, _) = 1
  rw [Fin.prod_univ_one]
  let h := Fin.take 1 (by decide) oneStep.states
  change (twoState false r).prob false (σ 0 h).val true = 1
  rw [first_action_eq_true σ h rfl]
  exact PMF.pure_apply_self true

private theorem oneStep_reward (allowLoop : Bool) (r : ℝ≥0∞) :
    oneStep.reward (twoState allowLoop r) = r := by
  unfold FirstHitPath.reward
  change (∑ i : Fin 1, _) = r
  rw [Fin.sum_univ_one]
  rfl

-- All other first-hit sequences either cannot have length zero or start with a
-- transition from `false` to `false`, which has probability zero in this model.
private theorem weight_eq_zero_of_ne_oneStep {r : ℝ≥0∞} (σ : (twoState false r).Scheduler)
    (p : FirstHitPath false target) (hp : p ≠ oneStep) : p.weight (twoState false r) σ = 0 := by
  obtain ⟨n, states, start, last, before⟩ := p
  cases n with
  | zero => exact (Bool.false_ne_true (start.symm.trans ((mem_target _).mp last))).elim
  | succ n =>
    cases n with
    | zero => exact (hp (eq_oneStep_of_length _ rfl)).elim
    | succ n =>
      unfold FirstHitPath.weight
      refine Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (n + 2))) ?_
      have hs : states (0 : Fin (n + 2)).succ = false := by
        have h := before (1 : Fin (n + 2))
        cases ht : states (0 : Fin (n + 2)).succ with
        | false => rfl
        | true => exact (h (show states (1 : Fin (n + 2)).castSucc ∈ target from ht)).elim
      have ha := first_action_eq_true σ (Fin.take 1 (by omega) states) start
      change (twoState false r).prob (states 0) _ (states (0 : Fin (n + 2)).succ) = 0
      rw [hs]
      simp [twoState, row, ha, start, PMF.pure_apply]

-- A zero-step first hit collects no reward, even at a state with infinite reward.
private theorem at_target_sums (σ : (twoState false 3).Scheduler) :
    (∑' p : FirstHitPath true target, p.weight (twoState false 3) σ) = 1 ∧
      (∑' p : FirstHitPath true target, p.weight (twoState false 3) σ *
        p.reward (twoState false 3)) = 0 := by
  constructor
  · rw [tsum_eq_single atTarget (fun p hp => (hp (eq_atTarget p)).elim)]
    exact Fin.prod_univ_zero _
  · exact tsum_eq_zero_iff.mpr fun p => by
      rw [eq_atTarget p]
      have hz : atTarget.reward (twoState false 3) = 0 := Fin.sum_univ_zero _
      rw [hz, mul_zero]

-- Compute the hit probability and the weighted reward without the expectation definition.
private theorem immediate_sums (σ : (twoState false 3).Scheduler) :
    (∑' p : FirstHitPath false target, p.weight (twoState false 3) σ) = 1 ∧
      (∑' p : FirstHitPath false target, p.weight (twoState false 3) σ *
        p.reward (twoState false 3)) = 3 := by
  constructor
  · rw [tsum_eq_single oneStep (weight_eq_zero_of_ne_oneStep σ), oneStep_weight]
  · rw [tsum_eq_single oneStep (fun p hp => by rw [weight_eq_zero_of_ne_oneStep σ p hp, zero_mul]),
      oneStep_weight, oneStep_reward, one_mul]

-- The looping scheduler has no positive-weight first-hit path: its last
-- transition would have to go from `false` to `true` under the self-loop action.
private theorem loop_weight_zero (r : ℝ≥0∞) (p : FirstHitPath false target) :
    p.weight (twoState true r) (loop r) = 0 := by
  obtain ⟨n, states, start, last, before⟩ := p
  cases n with
  | zero => exact (Bool.false_ne_true (start.symm.trans ((mem_target _).mp last))).elim
  | succ n =>
    unfold FirstHitPath.weight
    refine Finset.prod_eq_zero (Finset.mem_univ (Fin.last n)) ?_
    have hs : states (Fin.last n).castSucc = false := by
      cases ht : states (Fin.last n).castSucc with
      | false => rfl
      | true => exact (before (Fin.last n) ht).elim
    simp [twoState, row, loop, hs, (mem_target _).mp last, PMF.pure_apply]

example : (∑' p : FirstHitPath false target, p.weight (twoState true 3) (loop 3)) = 0 :=
  tsum_eq_zero_iff.mpr (loop_weight_zero 3)

example : oneStep.weight (twoState true 3) (hitNow true 3) = 1 := by
  unfold FirstHitPath.weight
  change (∏ i : Fin 1, _) = 1
  rw [Fin.prod_univ_one]
  exact PMF.pure_apply_self true

-- An impossible path does not contribute, even though its cumulative reward is infinite.
example : oneStep.reward (twoState true ∞) = ∞ ∧
    oneStep.weight (twoState true ∞) (loop ∞) * oneStep.reward (twoState true ∞) = 0 := by
  rw [oneStep_reward, loop_weight_zero, zero_mul]
  exact ⟨rfl, rfl⟩

-- Clients: the all-schedulers guard succeeds for the forced hit, and fails
-- when a self-loop is also available, even though another scheduler can hit.
example : (twoState false 3).expectedTargetReward false target target_nonempty = 3 := by
  let : Nonempty (twoState false 3).Scheduler := ⟨hitNow false 3⟩
  simp [StateRewardMDP.expectedTargetReward, fun σ => (immediate_sums σ).1,
    fun σ => (immediate_sums σ).2]

example : (twoState false 3).expectedTargetReward true target target_nonempty = 0 := by
  let : Nonempty (twoState false 3).Scheduler := ⟨hitNow false 3⟩
  simp [StateRewardMDP.expectedTargetReward, fun σ => (at_target_sums σ).1,
    fun σ => (at_target_sums σ).2]

example : (twoState true 3).expectedTargetReward false target target_nonempty = ∞ := by
  have hsum : (∑' p : FirstHitPath false target, p.weight (twoState true 3) (loop 3)) = 0 :=
    tsum_eq_zero_iff.mpr (loop_weight_zero 3)
  have hmin : (⨅ σ : (twoState true 3).Scheduler,
      ∑' p : FirstHitPath false target, p.weight (twoState true 3) σ) = 0 :=
    le_antisymm (hsum ▸ iInf_le _ (loop 3)) bot_le
  simp [StateRewardMDP.expectedTargetReward, hmin]

-- A fair branch from `none` either hits immediately or goes through `some false`.
-- At `some false`, only action `true` goes to the target.
private noncomputable def forkRow (s : Option Bool) (a : Bool) : PMF (Option Bool) :=
  match s with
  | none => (Cslib.Probability.PMF.uniformOfFintype Bool).map some
  | some b => PMF.pure (some (b || a))

private noncomputable def fork : StateRewardMDP (Option Bool) Bool where
  prob s a := ⇑(forkRow s a)
  reward s _ := match s with
    | none => 2
    | some false => 4
    | some true => ∞
  initialState := none
  reward_independent := fun _ _ _ => rfl
  prob_zero_or_pmf := fun s a => Or.inr ⟨forkRow s a, rfl⟩
  exists_enabled := fun s => ⟨true, forkRow s true, rfl⟩

private noncomputable def takeDetour (rememberOrigin : Bool) : fork.Scheduler :=
  fun n h =>
    let a := rememberOrigin && (h 0).isNone && (n == 1)
    ⟨a, forkRow (h (Fin.last n)) a, rfl⟩

private def detour : FirstHitPath (none : Option Bool) ({some true} : Set (Option Bool)) where
  length := 2
  states := ![none, some false, some true]
  start_eq := rfl
  last_mem := rfl
  before_notMem := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · rw [Subsingleton.elim j 0]
      simp

-- The first factor is one half. At the second step the scheduler uses the
-- *initial* observation (`none`); without that choice the same path has weight zero.
private theorem detour_weight (rememberOrigin : Bool) :
    detour.weight fork (takeDetour rememberOrigin) = if rememberOrigin then (2 : ℝ≥0∞)⁻¹ else 0 := by
  unfold FirstHitPath.weight
  change (∏ i : Fin 2, _) = _
  rw [Fin.prod_univ_two]
  have h : forkRow none false (some false) = (2 : ℝ≥0∞)⁻¹ := by
    rw [forkRow, PMF.map_apply, tsum_eq_single false]
    · simp [Fintype.card_bool]
    · intro b hb
      cases b <;> simp_all
  cases rememberOrigin with
  | false =>
    change forkRow none false (some false) * forkRow (some false) false (some true) = 0
    simp [forkRow, PMF.pure_apply]
  | true =>
    change forkRow none false (some false) * forkRow (some false) true (some true) = (2 : ℝ≥0∞)⁻¹
    rw [h]
    simp [forkRow, PMF.pure_apply]

example : detour.weight fork (takeDetour true) = (2 : ℝ≥0∞)⁻¹ := detour_weight true

example : detour.weight fork (takeDetour false) = 0 := detour_weight false

example : detour.reward fork = 6 := by
  unfold FirstHitPath.reward
  change (∑ i : Fin 2, _) = 6
  rw [Fin.sum_univ_two]
  change (2 : ℝ≥0∞) + 4 = 6
  norm_num

end Cslib.Algorithms.Lean.MarkovDecision.Tests
