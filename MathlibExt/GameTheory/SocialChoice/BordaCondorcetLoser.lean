/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.SocialChoice.VotingRules
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset

public section

namespace MathlibExt.GameTheory.SocialChoice

open ArrowWanted CondorcetCycle Finset

private lemma borda_eq_sum_support {A I : Type*} [Fintype A] [Fintype I] (P : Profile A I) (a : A) :
    bordaScore P a = ∑ b, (supporters P a b).card := by
  classical
  simp only [bordaScore, supporters, card_filter]
  rw [sum_comm]

/-- **A Condorcet loser cannot win the Borda count.** In a finite election with strict rankings
and at least two alternatives, a candidate who loses every head-to-head contest by strict
majority is not among the candidates with maximum Borda score. Here a ballot gives a candidate
one point for each alternative ranked below that candidate. Karlin and Peres instead assign one
point to the last-ranked alternative.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, §13.5(3), p. 220, defines the loser criterion; §13.6,
p. 222, states it for Borda with points $m$ through $1$ and arbitrary tie-breaking. For finite
strict ballots on $m\ge 2$ alternatives, the result proved here uses points $m-1$ through $0$:
a candidate strictly beaten by every rival cannot even tie for the largest total. -/
theorem notMem_bordaWinners_of_condorcetLoser {A I : Type*} [Fintype A] [Nontrivial A]
    [DecidableEq A] [Fintype I] (P : Profile A I) (a : A)
    (h : ∀ b, b ≠ a → MajorityPrefers P b a) : a ∉ winners (fun x ↦ (bordaScore P x : ℤ)) := by
  classical
  let row (x : A) := ∑ y, (supporters P x y).card
  let col (x : A) := ∑ y, (supporters P y x).card
  have balance (x : A) : row x + col x = (Fintype.card A - 1) * Fintype.card I := by
    rw [show row x + col x = ∑ y, ((supporters P x y).card + (supporters P y x).card) from
      (sum_add_distrib ..).symm]
    have hp (y : A) : (supporters P x y).card + (supporters P y x).card =
        if y = x then 0 else Fintype.card I := by
      by_cases he : y = x
      · subst y; simp [supporters, (P _).irrefl]
      · have hc : (univ.filter fun i ↦ ¬ (P i).lt x y) = supporters P y x := by
          ext i
          simp only [mem_filter, mem_univ, true_and, supporters]
          exact ⟨fun hn ↦ ((P i).total (Ne.symm he)).resolve_left hn,
            fun hy hx ↦ (P i).irrefl y ((P i).trans hy hx)⟩
        rw [ite_eq_right he, ← hc, supporters, card_filter_add_card_filter_not, card_univ]
    simp_rw [hp]
    rw [sum_ite]
    have he : univ.filter (fun y ↦ ¬y = x) = univ.erase x := by ext; simp
    simp [he]
  have negbal : row a < col a := by
    have hlt (b : A) (hb : b ≠ a) : (supporters P a b).card < (supporters P b a).card := by
      have hn := (majorityPrefers_iff_netPreference_pos P b a).mp (h b hb)
      simpa [netPreference, supporters] using hn
    obtain ⟨b, hb⟩ := exists_ne a
    apply sum_lt_sum _ ⟨b, mem_univ _, hlt b hb⟩
    intro y _
    rcases eq_or_ne y a with rfl | hy
    · exact le_rfl
    · exact (hlt y hy).le
  intro hw
  have maxrow (b : A) : row b ≤ row a := by
    have hg := (mem_filter.mp hw).2 b
    simpa only [borda_eq_sum_support, Int.ofNat_le] using hg
  have hlt (b : A) : row b < col b := by
    have := balance a
    have := balance b
    have := maxrow b
    omega
  have ht := sum_lt_sum_of_nonempty (univ_nonempty : (univ : Finset A).Nonempty) (fun b _ ↦ hlt b)
  exact (ne_of_lt ht) (sum_comm : (∑ b, row b) = ∑ b, col b)

end MathlibExt.GameTheory.SocialChoice
