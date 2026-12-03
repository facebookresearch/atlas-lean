/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.Diameter
import Mathlib.Tactic.NormNum

/-!
# Tests for the diameter of a Markov decision process

Three two-state MDPs with one action:

* `switch` moves to the other state: every hitting time of the other state is `1`, so the
  diameter is `1` and the MDP is communicating, while the first return to the start takes `2`
  steps;
* `coin` moves to either state with probability `1/2`: `P(T > t) = (1/2)^t` for every pair of
  states, first returns included, so every expected hitting time is `2`, the diameter is `2`, and
  the stochastic shortest path value of reaching a state is `2`;
* `stay` never moves: the other state is never reached, so its expected hitting time and the
  diameter are infinite and the MDP is not communicating.
-/

set_option autoImplicit false

open Filter Topology
open scoped ENNReal

namespace Cslib.Algorithms.Lean.MarkovDecision

-- On two states, the sum over the states other than `s'` has one term.
private theorem sum_ne_bool (s' : Bool) (f : Bool → ℝ≥0∞) : ∑ y with y ≠ s', f y = f (!s') := by
  cases s' <;> simp [Finset.sum_filter]

-- With one action, the stationary deterministic policy is unique.
private theorem policy_eq (π : Bool → Unit) : π = fun _ => () := Subsingleton.elim _ _

/-! ## A deterministic switch -/

/-- Two states; the only action moves to the other state. -/
private def switch : MDP Bool Unit ℝ where
  reward _ _ := 0
  prob x _ y := if y = x then 0 else 1

private theorem switch_prob (x : Bool) (a : Unit) (y : Bool) :
    switch.prob x a y = if y = x then 0 else 1 := rfl

private theorem switch_stochastic : switch.Stochastic := by
  refine ⟨fun x a y => ?_, fun x a => ?_⟩
  · rw [switch_prob]
    split_ifs <;> norm_num
  · cases x <;> simp [switch_prob]

-- From a state, the other state is reached at the first step.
private theorem switch_tail_succ (s s' : Bool) (hs : s ≠ s') (t : ℕ) :
    MDP.hittingTimeTail switch switch_stochastic (fun _ => ()) s s' (t + 1) = 0 := by
  rw [MDP.hittingTimeTail_succ, sum_ne_bool]
  cases s <;> cases s' <;> simp_all [switch_prob]

private theorem switch_expectedHittingTime (s s' : Bool) (hs : s ≠ s') :
    MDP.expectedHittingTime switch switch_stochastic (fun _ => ()) s s' = 1 := by
  rw [MDP.expectedHittingTime, tsum_eq_single 0 fun t ht => ?_, MDP.hittingTimeTail_zero]
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht
  exact switch_tail_succ s s' hs t

example : MDP.diameter switch switch_stochastic = 1 := by
  refine le_antisymm (iSup_le fun s => iSup_le fun s' => iSup_le fun hs => ?_)
    (MDP.one_le_diameter _ _)
  exact (iInf_le _ (fun _ => ())).trans (switch_expectedHittingTime s s' hs).le

-- The other state is first reached at step `1` with probability `1`.
example (s s' : Bool) (hs : s ≠ s') :
    MDP.hittingTimeMass switch switch_stochastic (fun _ => ()) s s' 1 = 1 := by
  have h := MDP.hittingTimeTail_eq_add_mass switch switch_stochastic (fun _ => ()) s s' 0
  rwa [MDP.hittingTimeTail_zero, switch_tail_succ s s' hs, zero_add, eq_comm] at h

example : MDP.Communicating switch switch_stochastic := by
  rw [MDP.communicating_iff]
  intro s s' hs
  refine ⟨fun _ => (), tendsto_atTop_of_eventually_const (i₀ := 1) fun t ht => ?_⟩
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' ht
  exact switch_tail_succ s s' hs t

-- The hitting time of the start state is the first return to it, after two steps, not `0`.
example : MDP.expectedHittingTime switch switch_stochastic (fun _ => ()) false false = 2 := by
  have h1 : MDP.hittingTimeTail switch switch_stochastic (fun _ => ()) false false 1 = 1 := by
    rw [MDP.hittingTimeTail_succ, sum_ne_bool, MDP.hittingTimeTail_zero]
    simp [switch_prob]
  have h2 (t : ℕ) :
      MDP.hittingTimeTail switch switch_stochastic (fun _ => ()) false false (t + 2) = 0 := by
    rw [MDP.hittingTimeTail_succ, sum_ne_bool, Bool.not_false,
      switch_tail_succ true false (by decide), mul_zero]
  rw [MDP.expectedHittingTime, tsum_eq_sum (s := Finset.range 2) fun t ht => ?_]
  · simp [Finset.sum_range_succ, MDP.hittingTimeTail_zero, h1, one_add_one_eq_two]
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 (Finset.mem_range.not.1 ht))
    exact h2 t

/-! ## A fair coin -/

/-- Two states; the only action moves to either state with probability `1/2`. -/
private noncomputable def coin : MDP Bool Unit ℝ where
  reward _ _ := 0
  prob _ _ _ := 1 / 2

private theorem coin_prob (x : Bool) (a : Unit) (y : Bool) : coin.prob x a y = 1 / 2 := rfl

private theorem coin_stochastic : coin.Stochastic :=
  ⟨fun _ _ _ => by norm_num [coin_prob], fun _ _ => by norm_num [coin_prob]⟩

private theorem coin_tail (s s' : Bool) (t : ℕ) :
    MDP.hittingTimeTail coin coin_stochastic (fun _ => ()) s s' t = (1 / 2) ^ t := by
  have hhalf : ENNReal.ofReal (1 / 2) = 1 / 2 := by
    rw [one_div, one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  induction t generalizing s with
  | zero => rw [MDP.hittingTimeTail_zero, pow_zero]
  | succ t ih =>
    rw [MDP.hittingTimeTail_succ, sum_ne_bool, ih, coin_prob, hhalf, pow_succ, mul_comm]

private theorem coin_expectedHittingTime (s s' : Bool) :
    MDP.expectedHittingTime coin coin_stochastic (fun _ => ()) s s' = 2 := by
  simp only [MDP.expectedHittingTime, coin_tail, ENNReal.tsum_geometric]
  norm_num [ENNReal.one_sub_inv_two]

example : MDP.diameter coin coin_stochastic = 2 := by
  refine le_antisymm (iSup_le fun s => iSup_le fun s' => iSup_le fun _ => ?_) ?_
  · exact (iInf_le _ (fun _ => ())).trans (coin_expectedHittingTime s s').le
  · refine le_iSup_of_le false (le_iSup_of_le true (le_iSup_of_le (by decide)
      (le_iInf fun π => ?_)))
    rw [policy_eq π, coin_expectedHittingTime]

-- Reaching `true` is a stochastic shortest path problem in which the policy is proper; its value
-- is the expected hitting time.
example : sspValue (coin.stopAt true) (fun _ => ()) false = 2 := by
  have hproper : (coin.stopAt true).Proper (fun _ => ()) := by
    intro x
    cases x <;> norm_num [MDP.Proper, transitionMatrix, MDP.stopAt, coin_prob, sq,
      Matrix.mul_apply]
  have h := MDP.expectedHittingTime_eq_sspValue coin coin_stochastic (fun _ => ()) false true
    hproper
  rw [coin_expectedHittingTime, eq_comm, ENNReal.ofReal_eq_ofNat] at h
  exact h

/-! ## Absorbing states -/

/-- Two states; the only action stays in the current state. -/
private def stay : MDP Bool Unit ℝ where
  reward _ _ := 0
  prob x _ y := if y = x then 1 else 0

private theorem stay_prob (x : Bool) (a : Unit) (y : Bool) :
    stay.prob x a y = if y = x then 1 else 0 := rfl

private theorem stay_stochastic : stay.Stochastic := by
  refine ⟨fun x a y => ?_, fun x a => ?_⟩
  · rw [stay_prob]
    split_ifs <;> norm_num
  · cases x <;> simp [stay_prob]

private theorem stay_tail (t : ℕ) :
    MDP.hittingTimeTail stay stay_stochastic (fun _ => ()) false true t = 1 := by
  induction t with
  | zero => exact MDP.hittingTimeTail_zero _ _ _ _ _
  | succ t ih =>
    rw [MDP.hittingTimeTail_succ, sum_ne_bool, Bool.not_true, ih, stay_prob]
    simp

private theorem stay_not_tendsto (π : Bool → Unit) :
    ¬ Tendsto (MDP.hittingTimeTail stay stay_stochastic π false true) atTop (𝓝 0) := by
  rw [policy_eq π, show MDP.hittingTimeTail stay stay_stochastic (fun _ => ()) false true =
    fun _ => 1 from funext stay_tail]
  exact fun h => one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)

example : MDP.diameter stay stay_stochastic = ∞ :=
  (MDP.diameter_eq_top_iff _ _).2 ⟨false, true, by decide, stay_not_tendsto⟩

example : ¬ MDP.Communicating stay stay_stochastic := by
  rw [MDP.communicating_iff]
  intro h
  obtain ⟨π, hπ⟩ := h false true (by decide)
  exact stay_not_tendsto π hπ

-- The expected hitting time of a state that is never reached is infinite.
example : MDP.expectedHittingTime stay stay_stochastic (fun _ => ()) false true = ∞ := by
  simp [MDP.expectedHittingTime, stay_tail]

-- The hitting time is `∞` with probability `1`: no finite time has positive mass.
example : ∑' k, MDP.hittingTimeMass stay stay_stochastic (fun _ => ()) false true k = 0 := by
  have h := MDP.tsum_hittingTimeMass_add_iInf stay stay_stochastic (fun _ => ()) false true
  simp only [stay_tail, ciInf_const] at h
  exact (ENNReal.add_left_inj ENNReal.one_ne_top).1 (h.trans (zero_add 1).symm)

end Cslib.Algorithms.Lean.MarkovDecision
