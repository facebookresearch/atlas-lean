/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.HistoryPolicyStationary
import CSLibExt.Algorithms.Lean.MDP.AverageCost
import MathlibExt.Probability.ProbabilityMassFunction.Uniform
import Mathlib.Tactic.NormNum

/-!
# Tests for stationary policies as history-dependent policies

Values of embedded stationary policies on a one-state and a two-state MDP, marginal consistency
for a history-dependent randomized policy, and the embedded policy as the attaining policy of the
average-cost verification theorem.
-/

set_option autoImplicit false

open Filter Topology

namespace Cslib.Algorithms.Lean.MarkovDecision

/-- One state; action `true` pays `1`, action `false` pays `0`. -/
private def toy : MDP Unit Bool ℝ where
  reward _ a := if a then 1 else 0
  prob _ _ _ := 1

private theorem toy_stochastic : toy.Stochastic := by
  constructor
  · intro s a s'
    simp [toy]
  · intro s a
    simp [toy]

-- The first reward is not discounted: the value is `1 / (1 - 1/2) = 2`, not `1`.
example : HistoryPolicy.discountedValue toy toy_stochastic
    (HistoryPolicy.ofStationary fun _ => true) () (1 / 2) = 2 := by
  rw [HistoryPolicy.discountedValue_ofStationary toy toy_stochastic () (by norm_num)
    (by norm_num)]
  have h : (fun _ : Unit => (2 : ℝ)) = policyValue toy (1 / 2) toy_stochastic (by norm_num)
      (by norm_num) (fun _ => true) := by
    refine eq_policyValue_of_policyBellman_eq toy_stochastic _ _ _ (funext fun s => ?_)
    norm_num [policyBellman, qValue, toy]
  rw [← h]

-- The same value computed from the trajectory laws, without the embedding theorem: every stage
-- pays `1`, and `∑ t, (1/2) ^ t = 2`.
example : HistoryPolicy.discountedValue toy toy_stochastic
    (HistoryPolicy.ofStationary fun _ => true) () (1 / 2) = 2 := by
  have hr (t : ℕ) : HistoryPolicy.expectedReward toy toy_stochastic
      (HistoryPolicy.ofStationary fun _ => true) () t = 1 := by
    have hmass := (isRowStochastic_ofPMF fun _ : Unit => HistoryPolicy.law toy toy_stochastic
      (HistoryPolicy.ofStationary fun _ : Unit => true) () t).2 ()
    change (∑ x, (HistoryPolicy.law toy toy_stochastic _ () t x).toReal) = 1 at hmass
    unfold HistoryPolicy.expectedReward
    rw [HistoryPolicy.sum_law_succ_mul toy toy_stochastic _ () t
      fun x a _ => toy.reward (History.last t x) a]
    simpa [toy, Fintype.sum_bool] using hmass
  unfold HistoryPolicy.discountedValue
  simp only [hr, mul_one]
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

-- The embedded policy follows `σ`: playing `false` is worth `0`.
example : HistoryPolicy.discountedValue toy toy_stochastic
    (HistoryPolicy.ofStationary fun _ => false) () (1 / 2) = 0 := by
  rw [HistoryPolicy.discountedValue_ofStationary toy toy_stochastic () (by norm_num)
    (by norm_num)]
  have h : (fun _ : Unit => (0 : ℝ)) = policyValue toy (1 / 2) toy_stochastic (by norm_num)
      (by norm_num) (fun _ => false) := by
    refine eq_policyValue_of_policyBellman_eq toy_stochastic _ _ _ (funext fun s => ?_)
    norm_num [policyBellman, qValue, toy]
  rw [← h]

/-- Two states; state `true` pays `1`, state `false` pays `0`; action `true` moves to `true` and
action `false` moves to `false`. -/
private def jump : MDP Bool Bool ℝ where
  reward s _ := if s then 1 else 0
  prob _ a s' := if s' = a then 1 else 0

private theorem jump_stochastic : jump.Stochastic := by
  constructor
  · intro s a s'
    by_cases h : s' = a <;> simp [jump, h]
  · intro s a
    cases a <;> simp [jump]

-- From `false`, the rewards are `0, 1, 1, …`: the value is `γ / (1 - γ) = 1` at `γ = 1/2`. The
-- current state pays at stage `t`, before the transition.
example : HistoryPolicy.discountedValue jump jump_stochastic
    (HistoryPolicy.ofStationary fun _ => true) false (1 / 2) = 1 := by
  rw [HistoryPolicy.discountedValue_ofStationary jump jump_stochastic false (by norm_num)
    (by norm_num)]
  have h : (fun s : Bool => if s then (2 : ℝ) else 1) = policyValue jump (1 / 2) jump_stochastic
      (by norm_num) (by norm_num) (fun _ => true) := by
    refine eq_policyValue_of_policyBellman_eq jump_stochastic _ _ _ (funext fun s => ?_)
    cases s <;> norm_num [policyBellman, qValue, jump, Fintype.sum_bool]
  rw [← h]
  norm_num

-- The state never changes, but the policy copies the previous action after a fair first draw.
private noncomputable def copyPolicy :
    HistoryPolicy (fun _ : Unit => Set.univ : Unit → Set Bool) where
  actionLaw
    | 0, _ => PMF.uniformFintype Bool
    | _ + 1, h => PMF.pure h.2.1
  available_mass _ _ _ ha := (ha (Set.mem_univ _)).elim

-- Marginal consistency for a history-dependent randomized policy, as PMFs.
example : (HistoryPolicy.law toy toy_stochastic copyPolicy () 2).map Prod.fst =
    HistoryPolicy.law toy toy_stochastic copyPolicy () 1 :=
  HistoryPolicy.map_fst_law_succ toy toy_stochastic copyPolicy () 1

-- The extensions of the prefix `((), false, ())` keep its mass `1/2`, although only the
-- extension that repeats `false` has positive mass.
example : ∑ q : Bool × Unit,
    (HistoryPolicy.law toy toy_stochastic copyPolicy () 2 (((), false, ()), q)).toReal = 1 / 2 := by
  rw [HistoryPolicy.sum_law_succ_toReal toy toy_stochastic copyPolicy () 1 ((), false, ()),
    HistoryPolicy.law_toReal_apply_succ toy toy_stochastic copyPolicy () 0 () false (),
    HistoryPolicy.law_toReal_apply toy toy_stochastic copyPolicy () 0 ()]
  norm_num [HistoryPolicy.weight, HistoryPolicy.factors, History.origin, copyPolicy, toy,
    PMF.uniformFintype_apply]

-- The embedded policy meets the hypothesis on the attaining policy of the average-cost
-- verification theorem. Reading `toy`'s reward as a cost, `g = 0` and `h = 0` satisfy the
-- inequality, `σ = false` attains it, and its average cost tends to `0`.
example : Tendsto (fun N : ℕ => (∑ t ∈ Finset.range N,
    (HistoryPolicy.ofStationary fun _ : Unit => false).expectedReward toy toy_stochastic () t) /
      N) atTop (𝓝 0) := by
  refine (average_cost_verification toy_stochastic (g := 0) (h := fun _ => 0) ?_).2
    (fun _ => false) ?_ _ (fun t x => HistoryPolicy.ofStationary_actionLaw _ t x) ()
  · intro s a
    cases a <;> norm_num [toy]
  · intro s
    norm_num [toy]

#print axioms HistoryPolicy.ofStationary_actionLaw
#print axioms HistoryPolicy.sum_law_succ_mul
#print axioms HistoryPolicy.sum_law_succ_toReal
#print axioms HistoryPolicy.map_fst_law_succ
#print axioms HistoryPolicy.discountedValue_ofStationary

end Cslib.Algorithms.Lean.MarkovDecision
