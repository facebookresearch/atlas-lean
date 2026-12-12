/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.QBellmanFixedPoint

/-!
# Tests for the fixed point of the Q-function Bellman operator

A two-state example: states `Bool`, one action, reward `1` in state `true` and `0` in state
`false`, every transition `1/2` and discount `1/2`. The Q-function equal to `1/2` at `false` and
`3/2` at `true` is fixed by `T^π`, so by uniqueness it is the action value; the matrix
`I - γ P^π` is invertible, and the Neumann series applied to the reward sums to that action value.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.Simplex.QBellmanFixedPointTest

open Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.Simplex
open Matrix

/-- Two states, one action, reward `1` in state `true`, every transition `1/2`. -/
noncomputable def coinMDP : MDP Bool Unit ℝ where
  reward s _ := if s then 1 else 0
  prob _ _ _ := 1 / 2

theorem coinMDP_stochastic : coinMDP.Stochastic :=
  ⟨fun _ _ _ => by norm_num [coinMDP], fun _ _ => by norm_num [coinMDP]⟩

/-- The only policy, which takes the one action. -/
noncomputable def unitPolicy : StochasticPolicy Bool Unit :=
  StochasticPolicy.ofDet fun _ => ()

theorem unitPolicy_prob (s : Bool) (a : Unit) : unitPolicy.prob s a = 1 := by
  simp [unitPolicy, StochasticPolicy.ofDet_prob]

/-- `1/2` at `false` and `3/2` at `true`. -/
noncomputable def qCoin (p : Bool × Unit) : ℝ :=
  if p.1 then 3 / 2 else 1 / 2

theorem stochQBellman_qCoin : stochQBellman coinMDP (1 / 2) unitPolicy qCoin = qCoin := by
  funext p
  rw [stochQBellman_apply]
  rcases p with ⟨_ | _, _⟩ <;>
    simp [qValue, coinMDP, StochasticPolicy.expect, unitPolicy_prob, qCoin] <;> norm_num

-- By uniqueness (item 2), the fixed point is the action value.
theorem stochQValue_coin :
    Function.uncurry (stochQValue coinMDP_stochastic (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) unitPolicy) = qCoin :=
  ((stochQValue_unique_fixedPoint coinMDP_stochastic (by norm_num) (by norm_num)
    unitPolicy).2.1 qCoin stochQBellman_qCoin).symm

example : stochQValue coinMDP_stochastic (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) unitPolicy true () = 3 / 2 := by
  have := congrFun stochQValue_coin (true, ())
  simpa [qCoin] using this

-- Item 3: `I - γ P^π` is invertible, so its determinant is nonzero.
example : (1 - (1 / 2 : ℝ) • stateActionKernel coinMDP unitPolicy).det ≠ 0 := by
  have h := (stochQValue_unique_fixedPoint coinMDP_stochastic (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) unitPolicy).2.2.1
  exact ((isUnit_iff_isUnit_det _).1 h).ne_zero

-- Item 3: the Neumann series applied to the reward sums to the action value.
example : HasSum (fun t : ℕ => (1 / 2 : ℝ) ^ t •
      (stateActionKernel coinMDP unitPolicy ^ t *ᵥ Function.uncurry coinMDP.reward)) qCoin := by
  have h := (stochQValue_unique_fixedPoint coinMDP_stochastic (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) unitPolicy).2.2.2.2.2
  rwa [stochQValue_coin] at h

end Cslib.Algorithms.Lean.MarkovDecision.Simplex.QBellmanFixedPointTest
