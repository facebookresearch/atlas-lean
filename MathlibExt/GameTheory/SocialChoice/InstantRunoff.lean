/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.SocialChoice.VotingRules

@[expose] public section

namespace MathlibExt.GameTheory.SocialChoice.InstantRunoff

open ArrowWanted CondorcetCycle Finset

variable {A I : Type*} [DecidableEq A] [Fintype I]

/-- **First-place votes on a remaining slate.** Count the ballots that put $a$ above every other
surviving candidate, for $a$ on the slate.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, §13.6, p. 221. -/
noncomputable def firstVotes (P : Profile A I) (S : Finset A) (a : A) : ℕ := by
  classical
  exact (univ.filter fun i ↦ a ∈ S ∧ ∀ b ∈ S, b ≠ a → (P i).lt a b).card

/-- **Possible instant-runoff winners.** A sole candidate wins. With two candidates the winner
must not lose the head-to-head vote. From a larger slate, remove one candidate with the fewest
first-place votes and repeat on the restricted ballots. Any tie can be resolved either way.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors’ version of 13 December 2016, §13.6, p. 221, gives elimination by fewest first choices and
a final majority vote. The singleton case, permission to eliminate any tied minimum, and
permission for either finalist to win a tied vote are conventions defined here. -/
inductive Wins (P : Profile A I) : Finset A → A → Prop where
  | sole (a : A) : Wins P {a} a
  | final (a b : A) (hne : a ≠ b) (h : ¬ MajorityPrefers P b a) : Wins P {a, b} a
  | drop {S : Finset A} {a b : A} (hsize : 2 < S.card) (hb : b ∈ S)
      (hle : ∀ c ∈ S, firstVotes P S b ≤ firstVotes P S c) (h : Wins P (S.erase b) a) : Wins P S a

/-- **The Condorcet loser criterion for instant runoff.** In an election on at least two
candidates with a finite electorate and strict ballots, a candidate losing to every other
member of the slate by strict majority cannot win instant runoff, regardless of tie-breaking.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, §13.6, p. 221; the statement for arbitrary tie-breaking is proved here. -/
theorem not_wins_of_condorcetLoser (P : Profile A I) {S : Finset A} {a : A} (hs : 2 ≤ S.card)
    (hl : ∀ b ∈ S, b ≠ a → MajorityPrefers P b a) : ¬ Wins P S a := by
  intro hw
  induction hw with
  | sole => simp at hs
  | final a b hne hn => exact hn (hl b (by simp) hne.symm)
  | drop hsize hb _ _ ih =>
    apply ih
    · rw [card_erase_of_mem hb]; omega
    · exact fun b hmem ↦ hl b (mem_of_mem_erase hmem)

end MathlibExt.GameTheory.SocialChoice.InstantRunoff
