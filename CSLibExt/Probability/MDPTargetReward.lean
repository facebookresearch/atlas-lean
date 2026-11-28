/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.StateReward

/-!
# Expected reward of reaching a target in a Markov decision process

For a Markov decision process with countable states, finite actions, and extended nonnegative
state rewards, and a nonempty target, we sum weights of finite first-hit paths. This gives the
reward up to but excluding the first visit, maximized over deterministic state-history schedulers
if the infimum of their hit probabilities is one, with value `∞` otherwise. The formula only
uses finite paths; it does not construct a measure on infinite trajectories.

## References

* Benjamin Lucien Kaminski, Joost-Pieter Katoen, Christoph Matheja, and Federico Olmedo,
  “Weakest Precondition Reasoning for Expected Run-Times of Probabilistic Programs,”
  *Programming Languages and Systems* (ESOP 2016), LNCS 9632, Springer, pp. 364–389,
  [§4, the two cases defining `ExpRew` before Definition 2](https://doi.org/10.1007/978-3-662-49498-1_15).
-/

@[expose] public section

open scoped ENNReal

namespace Cslib.Algorithms.Lean.MarkovDecision.StateRewardMDP

/-- **Expected reward of reaching a target in a Markov decision process.** Let `M` have
countably many states, finitely many actions, and extended nonnegative state rewards, and let
`T` be nonempty. For each deterministic state-history scheduler, the hit probability from `s`
is the sum of the weights of all finite first-hit paths from `s` to `T`. If the infimum of
these probabilities over schedulers is `1`, take the supremum over the same schedulers of the
sum of path weights times cumulative path rewards. Otherwise return `∞`.

Rewards are collected before, but not at, the first hit. A start already in `T` has just its
zero-step path, with weight `1` and reward `0`. A zero-weight path contributes `0` even if its
reward is infinite, by the `ENNReal` convention `0 * ∞ = 0`. The start `s` need not be the
designated initial state of `M`. See Kaminski, Katoen, Matheja and Olmedo, *Weakest Precondition
Reasoning for Expected Run-Times of Probabilistic Programs*, §4, the definition of `ExpRew`
immediately before Definition 2. -/
noncomputable def expectedTargetReward {S A : Type*} [Countable S] [Finite A]
    (M : StateRewardMDP S A) (s : S) (T : Set S) (_hT : T.Nonempty) : ℝ≥0∞ := by
  classical
  exact if (⨅ σ : M.Scheduler, ∑' p : FirstHitPath s T, p.weight M σ) = 1 then
    ⨆ σ : M.Scheduler, ∑' p : FirstHitPath s T, p.weight M σ * p.reward M
  else ∞

end Cslib.Algorithms.Lean.MarkovDecision.StateRewardMDP
