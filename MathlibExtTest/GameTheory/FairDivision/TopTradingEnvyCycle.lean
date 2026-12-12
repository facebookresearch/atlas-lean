/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.FairDivision.TopTradingEnvyCycle
import Mathlib.Tactic

/-!
# Tests for top-trading envy-cycle elimination

Two agents `false` and `true` and two chores of the same names. Each agent finds the chore of
its own name costly (`2`) and the other cheap (`1`). When each agent holds the chore of its own
name, each envies the other, so there is no sink; the two form a top-trading envy cycle, and after
swapping along it each agent is a sink. The allocation is EF1 although no agent is envy-free, and
the theorem gives a complete EF1 allocation of both chores.
-/

namespace MathlibExtTest.GameTheory.FairDivision.TopTradingEnvyCycle

open MathlibExt.GameTheory.FairDivision MathlibExt.GameTheory.FairDivision.TopTradingEnvyCycle

-- The chore of an agent's own name costs it `2`, the other `1`.
private noncomputable def cost (i : Bool) (S : Finset Bool) : ℝ :=
  (if i ∈ S then 2 else 0) + (if (!i) ∈ S then 1 else 0)

private theorem cost_mono (i : Bool) : Monotone (cost i) := by
  intro S T h
  unfold cost
  have h1 : (if i ∈ S then (2 : ℝ) else 0) ≤ if i ∈ T then 2 else 0 := by
    by_cases hs : i ∈ S
    · simp [hs, h hs]
    · by_cases ht : i ∈ T <;> simp [hs, ht]
  have h2 : (if (!i) ∈ S then (1 : ℝ) else 0) ≤ if (!i) ∈ T then 1 else 0 := by
    by_cases hs : (!i) ∈ S
    · simp [hs, h hs]
    · by_cases ht : (!i) ∈ T <;> simp [hs, ht]
  linarith

-- Each agent holds the chore of its own name.
private def own : Bool → Option Bool := fun g => some g

private theorem bundle_own (i : Bool) : Indivisible.bundle own (some i) = {i} := by
  ext x
  simp [Indivisible.bundle, own]

private theorem cost_own (i : Bool) : cost i (Indivisible.bundle own (some i)) = 2 := by
  rw [bundle_own]
  cases i <;> norm_num [cost]

private theorem cost_other (i : Bool) : cost i (Indivisible.bundle own (some (!i))) = 1 := by
  rw [bundle_own]
  cases i <;> norm_num [cost]

private theorem envies_own (i : Bool) : EnvyCycleElimination.Envy (-cost) own i (!i) := by
  rw [envy_neg_iff, cost_own, cost_other]
  norm_num

-- Each agent envies the other, so there is no sink.
example : ¬ ∃ i, IsSink cost own i := fun ⟨i, hi⟩ => hi (!i) (envies_own i)

-- Each agent points to the other in the top-trading envy graph.
private theorem isTopTradingEdge_own (i : Bool) : IsTopTradingEdge cost own i (!i) := by
  refine ⟨envies_own i, fun j => ?_⟩
  rw [cost_other]
  cases i <;> cases j <;> norm_num [bundle_own, cost]

-- The two agents form a top-trading envy cycle of length two.
private noncomputable def pairCycle : TopTradingCycle cost own where
  length := 2
  two_le := le_rfl
  agent t := decide (t = 1)
  injective := by decide
  edge t := by
    fin_cases t
    · exact isTopTradingEdge_own false
    · exact isTopTradingEdge_own true

-- After the swap, each agent is a sink.
example : IsSink cost pairCycle.swapped false := pairCycle.isSink_swapped_agent 0

example : IsSink cost pairCycle.swapped true := pairCycle.isSink_swapped_agent 1

-- The allocation is EF1, although each agent envies the other.
example : IsEF1 cost own := by
  intro i k hi
  refine ⟨i, by rw [bundle_own]; exact Finset.mem_singleton_self i, ?_⟩
  rw [bundle_own, Finset.erase_singleton]
  have h0 : cost i ∅ = 0 := by simp [cost]
  rw [h0]
  cases i <;> cases k <;> norm_num [bundle_own, cost]

-- The theorem gives a complete EF1 allocation of both chores.
example : ∃ A : Bool → Option Bool, (∀ g, ∃ i, A g = some i) ∧ IsEF1 cost A := by
  obtain ⟨-, -, ⟨A, hA⟩, hall⟩ := topTradingEnvyCycleElimination cost cost_mono [false, true]
    (by decide) (by decide)
  obtain ⟨hc, he, -⟩ := hall A hA
  exact ⟨A, hc, he⟩

end MathlibExtTest.GameTheory.FairDivision.TopTradingEnvyCycle
