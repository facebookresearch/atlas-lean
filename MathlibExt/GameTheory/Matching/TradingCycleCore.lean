/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.TopTradingCycles
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! TTC core argument with endowed houses. Any weakly improving reassignment to i
must use the house of a donor who leaves no later than i; if i strictly improves, the
donor leaves strictly earlier. The sum of leaving rounds is invariant under a permutation. -/
@[expose] public section

namespace MathlibExt.GameTheory.Matching.HousingMarket
variable {A H : Type*} [Finite A] [Nonempty A] (M : HousingMarket A H)

private theorem remaining_of_le_round {i : A} {k : ℕ} (h : k ≤ M.ttcRound i)
    : i ∈ M.ttcRemaining k := by
  have anti : Antitone M.ttcRemaining := antitone_nat_of_succ_le (fun t => by
    rw [M.ttcRemaining_succ]; exact Set.sdiff_subset)
  exact anti h (M.mem_topCycleAgents_ttcRound i).1

private theorem round_lt_of_improvement {i j : A} (h
    : (M.pref i).lt (M.endowment j) (M.ttcAllocation i)) :
    M.ttcRound j < M.ttcRound i := by
  rw [M.ttcAllocation_apply] at h
  by_contra! hle
  by_cases he : j = M.ttcTrade i
  · subst j; exact (M.pref i).irrefl _ h
  · have rev := (M.ttcAssign_best i (remaining_of_le_round M hle) he).1
    exact (M.pref i).irrefl _ ((M.pref i).trans rev h)

/-- With strict preferences, even weak improvement for every member and strict improvement
for one member cannot be achieved by a coalition permuting its original houses. -/
theorem ttcAllocation_mem_strictCore : M.ttcAllocation ∈ M.strictCore := by
  classical
  rintro S ⟨_, σ, hall, i, hi⟩
  have key (j : S) : M.ttcRound (σ j) ≤ M.ttcRound j := by
    rcases hall j with eq | h
    · have e : (σ j : A) = M.ttcTrade j := M.endowment.injective (eq.trans
        (M.ttcAllocation_apply j))
      rw [e, M.ttcRound_ttcTrade]
    · exact (round_lt_of_improvement M h).le
  have sumlt : (∑ j : S, M.ttcRound (σ j)) < ∑ j : S, M.ttcRound j :=
    Finset.sum_lt_sum (fun j _ => key j) ⟨i, Finset.mem_univ _, round_lt_of_improvement M hi⟩
  exact (ne_of_lt sumlt) (Equiv.sum_comp σ (fun j : S => M.ttcRound j))

/-- In particular Gale's algorithm produces a member of Shapley and Scarf's core (no
coalition can strictly improve the lot of every one of its members). -/
theorem ttcAllocation_mem_weakCore : M.ttcAllocation ∈ M.weakCore :=
  M.strictCore_subset_weakCore (ttcAllocation_mem_strictCore M)

end MathlibExt.GameTheory.Matching.HousingMarket
