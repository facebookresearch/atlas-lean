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

Consider a Markov decision process with countable states, finite actions, and extended
nonnegative state rewards, and a nonempty target. For each deterministic state-history
scheduler, summing the weights of finite first-hit paths gives the first-hit weight sum;
summing those weights times the cumulative rewards gives the weighted reward sum. The source
interprets the first-hit weight sum as a hit probability; this module does not prove that
interpretation or that the sum is at most `1`. The cumulative reward excludes the first target
state. If the infimum of the first-hit weight sums over schedulers is `1`, the expected target
reward is the supremum of the weighted reward sums over those schedulers. Otherwise it is `∞`.
No measure on infinite trajectories is needed.

Following the roadmap, this extends the finite nonnegative state rewards in ESOP 2016, §4,
to allow `∞` as a state reward.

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
`T` be nonempty. For each deterministic state-history scheduler, take the sum of the weights
of all finite first-hit paths from `s` to `T`. If the infimum of these sums over schedulers is
`1`, take the supremum over the same schedulers of the sum of path weights times cumulative
path rewards. Otherwise return `∞`. The source interprets each such sum as a hit probability;
this definition does not prove that interpretation or the bound by one.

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

/-- **Expected target reward when the first-hit weight sums have infimum one.** For an MDP `M`
with countable states, finite actions, and extended nonnegative state rewards, a start `s`,
and a nonempty target `T`, if the infimum over schedulers of the sums of first-hit path weights
is `1`, the expected target reward is the supremum of the scheduler weighted reward sums. -/
theorem expectedTargetReward_eq_iSup_of_iInf_eq_one {S A : Type*} [Countable S] [Finite A]
    (M : StateRewardMDP S A) (s : S) (T : Set S) (hT : T.Nonempty)
    (h : (⨅ σ : M.Scheduler, ∑' p : FirstHitPath s T, p.weight M σ) = 1) :
    M.expectedTargetReward s T hT =
      ⨆ σ : M.Scheduler, ∑' p : FirstHitPath s T, p.weight M σ * p.reward M := by
  unfold expectedTargetReward
  exact ite_eq_left h

/-- **Expected target reward when the first-hit weight sums do not have infimum one.** For an
MDP `M` with countable states, finite actions, and extended nonnegative state rewards, a start
`s`, and a nonempty target `T`, if the infimum over schedulers of the sums of first-hit path
weights is not `1`, the expected target reward is `∞`. -/
theorem expectedTargetReward_eq_top_of_iInf_ne_one {S A : Type*} [Countable S] [Finite A]
    (M : StateRewardMDP S A) (s : S) (T : Set S) (hT : T.Nonempty)
    (h : (⨅ σ : M.Scheduler, ∑' p : FirstHitPath s T, p.weight M σ) ≠ 1) :
    M.expectedTargetReward s T hT = ∞ := by
  unfold expectedTargetReward
  exact ite_eq_right h

end Cslib.Algorithms.Lean.MarkovDecision.StateRewardMDP
