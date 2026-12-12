/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.QBellmanComparison
public import CSLibExtTest.Algorithms.Lean.MDP.StochasticQBellmanTests

/-!
# Tests for the comparison of the Bellman optimality operator with the policies' operators

On the two-state chain `chain` of `StochasticQBellmanTests`, where the action names the next state
and action `true` earns `1`, with the Q-function `qTrue` equal to `2` at action `true` and `0` at
action `false`, so that `max_b qTrue (x, b) = 2`:

* for `γ = 1/2`, at the pair `(false, true)`, the uniform policy gives `T^π Q = 3/2`, strictly
  below `T Q = 2`, so the inequality can be strict;
* the Dirac policy at `true` is supported on the maximizing action, and gives `T^π Q = T Q`;
* the attaining policy of the theorem gives `T^π Q = 2` at `(false, true)`, the value of `T Q`;
* a negative control: for `γ = -1`, outside the hypothesis `γ ≥ 0`, the uniform policy gives
  `T^π Q = 0 > -1 = T Q` at `(false, true)`;
* a negative control for the transition values: on the chain `chainNeg` whose transition value to
  the named state is `-1`, outside the hypothesis that the transition values are nonnegative, the
  uniform policy gives `T^π Q = 1/2 > 0 = T Q` at `(false, true)` for `γ = 1/2`.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.Simplex.StochasticQBellmanTest.Comparison

open Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.Simplex
open Finset StochasticPolicy

theorem chain_prob_nonneg : ∀ s a s', 0 ≤ chain.prob s a s' := chain_stochastic.1

theorem qMax_qTrue (x : Bool) : qMax qTrue x = 2 := by
  refine le_antisymm (Finset.sup'_le _ _ fun b _ => ?_) ?_
  · cases b <;> norm_num [qTrue]
  · exact Finset.le_sup' (fun b => qTrue (x, b)) (Finset.mem_univ true)

theorem qBellman_qTrue (γ : ℝ) : qBellman chain γ qTrue (false, true) = 1 + γ * 2 := by
  simp [qBellman, qValue, qMax_qTrue, chain]

/-- The inequality is strict for the uniform policy at `(false, true)` when `γ = 1/2`. -/
example : stochQBellman chain (1 / 2) uniform qTrue (false, true) <
    qBellman chain (1 / 2) qTrue (false, true) := by
  rw [qBellman_qTrue]
  simp only [stochQBellman_apply, qValue, StochasticPolicy.expect, uniform_prob, qTrue, chain,
    Fintype.sum_bool]
  norm_num

/-- The uniform policy satisfies the inequality, as the theorem states. -/
example : stochQBellman chain (1 / 2) uniform qTrue ≤ qBellman chain (1 / 2) qTrue :=
  (qBellman_eq_max_stochQBellman chain_prob_nonneg (by norm_num) qTrue).1 uniform

/-- The Dirac policy at `true` is supported on the maximizing action, so it attains `T Q`. -/
example : stochQBellman chain (1 / 2) (ofDet fun _ => true) qTrue = qBellman chain (1 / 2) qTrue :=
  (qBellman_eq_max_stochQBellman chain_prob_nonneg (by norm_num) qTrue).2.1 _ fun x a ha => by
    rw [ofDet_prob] at ha
    split_ifs at ha with h
    · rw [h, qMax_qTrue]
      rfl
    · exact absurd rfl ha

/-- The attaining policy of the theorem gives `T Q = 2` at `(false, true)` when `γ = 1/2`. -/
example :
    ∃ π : StochasticPolicy Bool Bool, stochQBellman chain (1 / 2) π qTrue (false, true) = 2 := by
  obtain ⟨π, hπ⟩ :=
    (qBellman_eq_max_stochQBellman (γ := 1 / 2) chain_prob_nonneg (by norm_num) qTrue).2.2
  exact ⟨π, by rw [hπ, qBellman_qTrue]; norm_num⟩

/-- A negative control: for `γ = -1` the uniform policy exceeds `T Q` at `(false, true)`. -/
example : qBellman chain (-1) qTrue (false, true) <
    stochQBellman chain (-1) uniform qTrue (false, true) := by
  rw [qBellman_qTrue]
  simp only [stochQBellman_apply, qValue, StochasticPolicy.expect, uniform_prob, qTrue, chain,
    Fintype.sum_bool]
  norm_num

/-- The chain `chain` with the transition value `-1`, instead of `1`, to the named state. -/
def chainNeg : MDP Bool Bool ℝ where
  reward _ a := if a then 1 else 0
  prob _ a x' := if x' = a then -1 else 0

/-- A negative control: with a negative transition value, the uniform policy exceeds `T Q` at
`(false, true)` when `γ = 1/2`. -/
example : qBellman chainNeg (1 / 2) qTrue (false, true) <
    stochQBellman chainNeg (1 / 2) uniform qTrue (false, true) := by
  simp only [qBellman, qValue, qMax_qTrue, stochQBellman_apply, StochasticPolicy.expect,
    uniform_prob, qTrue, chainNeg, Fintype.sum_bool]
  norm_num

end Cslib.Algorithms.Lean.MarkovDecision.Simplex.StochasticQBellmanTest.Comparison
