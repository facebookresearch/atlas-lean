/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.EpsilonHorizon
import CSLibExt.Algorithms.Lean.MDP.HistoryPolicyStationary
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Regressions for the ε-horizon time and `T`-step discounted returns -/

open Filter Topology

namespace Cslib.Algorithms.Lean.MarkovDecision

-- At `Rmax = e / 2`, `γ = 1 / 2` and `ε = 1` the ε-horizon time is `2 * log e = 2`.
example : epsilonHorizonTime (Real.exp 1 / 2) (1 / 2) 1 = 2 := by
  have h : Real.exp 1 / 2 / (1 * (1 - 1 / 2)) = Real.exp 1 := by ring
  rw [epsilonHorizonTime, h, Real.log_exp]
  norm_num

-- At `Rmax = ε * (1 - γ)` the ε-horizon time is `0`, so every `T` meets the bound.
example : epsilonHorizonTime 1 (1 / 2) 2 = 0 := by
  norm_num [epsilonHorizonTime]

private noncomputable def twoState : MDP Bool Unit ℝ where
  reward s _ := if s then 6 else 2
  prob _ _ s' := if s' then 1 / 4 else 3 / 4

private theorem twoState_stochastic : twoState.Stochastic := by
  constructor
  · intro s a s'
    cases s' <;> norm_num [twoState]
  · intro s a
    norm_num [twoState, Fintype.sum_bool]

private noncomputable def onlyAction : HistoryPolicy (fun _ : Bool => Set.univ : Bool → Set Unit) where
  actionLaw _ _ := PMF.pure ()
  available_mass _ _ _ ha := (ha (Set.mem_univ _)).elim

private theorem twoState_mass (s : Bool) (a : Unit) (s' : Bool) :
    (HistoryPolicy.law twoState twoState_stochastic onlyAction false 1 (s, a, s')).toReal =
      (if s = false then twoState.prob s a s' else 0) := by
  rw [HistoryPolicy.law_toReal_apply_succ twoState twoState_stochastic onlyAction false 0 s a s',
    HistoryPolicy.law_toReal_apply twoState twoState_stochastic onlyAction false 0 s]
  cases s <;> simp [HistoryPolicy.weight, HistoryPolicy.factors, History.origin, History.last,
    onlyAction]

-- The return of the path `false, true, false` over its first two steps is `2 + 6 / 2`: the last
-- state earns nothing.
example : History.discountedReturn twoState (1 / 2) 2 ((false, (), true), (), false) = 5 := by
  norm_num [History.discountedReturn, History.last, twoState]

-- The zero-step return is `0`.
example :
    HistoryPolicy.truncatedDiscountedValue twoState twoState_stochastic onlyAction false (1 / 2) 0 =
      0 := by
  simp [HistoryPolicy.truncatedDiscountedValue, History.discountedReturn]

-- The one-step return from `false` is the reward `2` of `false`, not the expected reward of the
-- next state.
example :
    HistoryPolicy.truncatedDiscountedValue twoState twoState_stochastic onlyAction false (1 / 2) 1 =
      2 := by
  change (∑ p : Bool × (Unit × Bool),
    (HistoryPolicy.law twoState twoState_stochastic onlyAction false 1 p).toReal *
      History.discountedReturn twoState (1 / 2) 1 p) = 2
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Fintype.sum_unique]
  rw [twoState_mass true () true, twoState_mass true () false,
    twoState_mass false () true, twoState_mass false () false]
  norm_num [twoState, History.discountedReturn, History.last]

-- The two-step return from `false` averages the second reward over the next state:
-- `2 + (1 / 2) * (6 / 4 + 2 * 3 / 4) = 7 / 2`.
example :
    HistoryPolicy.truncatedDiscountedValue twoState twoState_stochastic onlyAction false (1 / 2) 2 =
      7 / 2 := by
  change (∑ p : (Bool × (Unit × Bool)) × (Unit × Bool),
    (HistoryPolicy.law twoState twoState_stochastic onlyAction false 2 p).toReal *
      History.discountedReturn twoState (1 / 2) 2 p) = 7 / 2
  simp_rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Fintype.sum_unique]
  simp only [HistoryPolicy.law_toReal_apply_succ twoState twoState_stochastic onlyAction false 1]
  rw [twoState_mass true () true, twoState_mass true () false,
    twoState_mass false () true, twoState_mass false () false]
  norm_num [twoState, onlyAction, History.discountedReturn, History.last]

-- With `Rmax = 6`, `γ = 1 / 2` and `ε = 12 / e` the ε-horizon time is `2`.
private theorem horizon_two : epsilonHorizonTime 6 (1 / 2) (12 / Real.exp 1) = 2 := by
  have h : (6 : ℝ) / (12 / Real.exp 1 * (1 - 1 / 2)) = Real.exp 1 := by
    field_simp
    ring
  rw [epsilonHorizonTime, h, Real.log_exp]
  norm_num

-- The hypotheses of `epsilon_horizon_truncation` for the chain, with `Rmax = 6`, `γ = 1 / 2` and
-- `ε = 12 / e`.
private theorem twoState_horizon {available : Bool → Set Unit} (π : HistoryPolicy available) :
    (∀ i : Bool, Tendsto (fun T : ℕ =>
        HistoryPolicy.truncatedDiscountedValue twoState twoState_stochastic π i (1 / 2) T) atTop
        (𝓝 (HistoryPolicy.discountedValue twoState twoState_stochastic π i (1 / 2)))) ∧
      ∀ T : ℕ, ((6 : ℝ) ≤ 12 / Real.exp 1 * (1 - 1 / 2) ∨
          epsilonHorizonTime 6 (1 / 2) (12 / Real.exp 1) ≤ T) → ∀ i : Bool,
        HistoryPolicy.truncatedDiscountedValue twoState twoState_stochastic π i (1 / 2) T ≤
            HistoryPolicy.discountedValue twoState twoState_stochastic π i (1 / 2) ∧
          HistoryPolicy.discountedValue twoState twoState_stochastic π i (1 / 2) ≤
            HistoryPolicy.truncatedDiscountedValue twoState twoState_stochastic π i (1 / 2) T +
              12 / Real.exp 1 :=
  HistoryPolicy.epsilon_horizon_truncation twoState twoState_stochastic π
    (R := fun s => if s then 6 else 2) (Rmax := 6) (γ := 1 / 2) (ε := 12 / Real.exp 1)
    (fun _ _ => rfl) (fun s => by cases s <;> norm_num) (fun s => by cases s <;> norm_num)
    (by norm_num) (by norm_num) (by positivity)

-- The `T`-step returns converge to the discounted value, with no condition on the horizon.
example {available : Bool → Set Unit} (π : HistoryPolicy available) :
    Tendsto (fun T : ℕ =>
        HistoryPolicy.truncatedDiscountedValue twoState twoState_stochastic π true (1 / 2) T)
      atTop (𝓝 (HistoryPolicy.discountedValue twoState twoState_stochastic π true (1 / 2))) :=
  (twoState_horizon π).1 true

-- So for every policy the two-step return from `false` is within `12 / e` of the discounted value.
private theorem twoState_truncation {available : Bool → Set Unit} (π : HistoryPolicy available) :
    HistoryPolicy.discountedValue twoState twoState_stochastic π false (1 / 2) ≤
      HistoryPolicy.truncatedDiscountedValue twoState twoState_stochastic π false (1 / 2) 2 +
        12 / Real.exp 1 :=
  ((twoState_horizon π).2 2 (Or.inr (by rw [horizon_two]; norm_num)) false).2

example :
    HistoryPolicy.discountedValue twoState twoState_stochastic onlyAction false (1 / 2) ≤
      HistoryPolicy.truncatedDiscountedValue twoState twoState_stochastic onlyAction false (1 / 2)
        2 + 12 / Real.exp 1 :=
  twoState_truncation onlyAction

-- For the policy that plays a map from states to actions, the limit is the Bellman fixed point
-- `policyValue`, so the bound applies to it.
example (σ : Bool → Unit) :
    policyValue twoState (1 / 2) twoState_stochastic (by norm_num) (by norm_num) σ false ≤
      HistoryPolicy.truncatedDiscountedValue twoState twoState_stochastic
        (HistoryPolicy.ofStationary σ) false (1 / 2) 2 + 12 / Real.exp 1 := by
  rw [← HistoryPolicy.discountedValue_ofStationary twoState twoState_stochastic false
    (by norm_num) (by norm_num) σ]
  exact twoState_truncation (HistoryPolicy.ofStationary σ)

end Cslib.Algorithms.Lean.MarkovDecision
