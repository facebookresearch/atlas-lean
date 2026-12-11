/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.TopTradingCycles
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! In a finite Shapley–Scarf market with strict preferences, the top trading cycles allocation
belongs to the strict core (Roth and Postlewaite, 1977, Theorem 2), hence also to the weak core.
The proof compares exit rounds when a coalition reallocates its original houses. -/
@[expose] public section

namespace MathlibExt.GameTheory.Matching.HousingMarket
variable {A H : Type*} [Finite A] [Nonempty A] (M : HousingMarket A H)

private theorem remaining_of_le_round {i : A} {k : ℕ} (h : k ≤ M.ttcRound i)
    : i ∈ M.ttcRemaining k := by
  have anti : Antitone M.ttcRemaining := antitone_nat_of_succ_le (fun t => by
    rw [M.ttcRemaining_succ]; exact Set.sdiff_subset)
  exact anti h (M.mem_topCycleAgents_ttcRound i).1

/-- **The original owner of a strictly preferred house leaves sooner.** If an agent strictly
prefers another original house to its top trading cycles assignment, that house was already
gone before the agent traded. The comparison is strict even for simultaneous trading cycles.

Source: A. E. Roth and A. Postlewaite, *Weak versus strong domination in a market with
indivisible goods*, [proof of Lemma 1, p. 135](https://stanford.edu/~alroth/papers/RothPostlewaite.JME1977.pdf#page=5),
for taking the best remaining good at each stage. The round comparison follows here. -/
theorem round_lt_of_improvement {i j : A} (h
    : (M.pref i).lt (M.endowment j) (M.ttcAllocation i)) :
    M.ttcRound j < M.ttcRound i := by
  rw [M.ttcAllocation_apply] at h
  by_contra! hle
  by_cases he : j = M.ttcTrade i
  · subst j; exact (M.pref i).irrefl _ h
  · have rev := (M.ttcAssign_best i (remaining_of_le_round M hle) he).1
    exact (M.pref i).irrefl _ ((M.pref i).trans rev h)

/-- No coalition can weakly block the top trading cycles allocation using its original houses:
all weakly gaining with one strict gain is impossible (Roth and Postlewaite, 1977, Theorem 2). -/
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

/-- The top trading cycles allocation is in the Shapley–Scarf weak core: no coalition can permute
its original houses so that every member strictly improves. -/
theorem ttcAllocation_mem_weakCore : M.ttcAllocation ∈ M.weakCore :=
  M.strictCore_subset_weakCore (ttcAllocation_mem_strictCore M)

end MathlibExt.GameTheory.Matching.HousingMarket
