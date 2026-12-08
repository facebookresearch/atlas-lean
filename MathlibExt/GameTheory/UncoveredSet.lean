/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SocialChoice.VotingRules

set_option autoImplicit false

/-!
# The uncovered set of a finite tournament

For a finite nonempty set of candidates and an odd finite electorate with strict
preferences, pairwise majority is a tournament. Candidate `a` covers `b` (`Covers`)
if `a` beats `b` by majority and beats every candidate that `b` beats by majority;
the uncovered set (`uncoveredSet`) holds the candidates covered by no candidate.
`uncoveredSet_properties` shows the uncovered set is nonempty, contains every Copeland
winner, and that each of its members reaches every candidate by a directed majority
path of length at most two.

Sources: N. R. Miller, "A New Solution Set for Tournaments and Majority Voting",
American Journal of Political Science 24(1) (1980); F. Brandt, V. Conitzer, U. Endriss,
J. Lang and A. D. Procaccia (eds.), Handbook of Computational Social Choice,
Cambridge University Press (2016).
-/

@[expose] public section

namespace MathlibExt.GameTheory.SocialChoice

open MathlibExt.GameTheory.SocialChoice.ArrowWanted (Profile)
open MathlibExt.GameTheory.SocialChoice.CondorcetCycle (MajorityPrefers)

/-- Candidate `a` covers `b` if `a` beats `b` by majority and beats every candidate that
`b` beats by majority. -/
def Covers {Alt Voter : Type*} [Fintype Voter] (P : Profile Alt Voter)
    (a b : Alt) : Prop :=
  MajorityPrefers P a b ∧ ∀ c : Alt, MajorityPrefers P b c → MajorityPrefers P a c

/-- The uncovered set consists of the candidates covered by no candidate. -/
def uncoveredSet {Alt Voter : Type*} [Fintype Voter] (P : Profile Alt Voter) : Set Alt :=
  {a | ∀ b : Alt, ¬ Covers P b a}

open Classical in
/-- Covering strictly increases the number of pairwise wins: every candidate beaten by
`b` is beaten by `a`, and `a` also beats `b` itself, which is not among `b`'s own wins
because no candidate beats itself by majority. -/
private theorem card_wins_lt_of_covers {Alt Voter : Type*} [Fintype Alt] [Fintype Voter]
    (P : Profile Alt Voter) {a b : Alt} (hcov : Covers P a b) :
    (Finset.univ.filter fun c => MajorityPrefers P b c).card <
      (Finset.univ.filter fun c => MajorityPrefers P a c).card := by
  simp only [Covers] at hcov
  obtain ⟨hmaj, hcov⟩ := hcov
  have hbmem : b ∈ Finset.univ.filter (fun c => MajorityPrefers P a c) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ b, hmaj⟩
  have hbnot : b ∉ Finset.univ.filter (fun c => MajorityPrefers P b c) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun h => not_majority_both P b b h h
  have hsub : Finset.univ.filter (fun c => MajorityPrefers P b c) ⊆
      Finset.univ.filter (fun c => MajorityPrefers P a c) := by
    intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    exact hcov c hc
  have hsub2 : insert b (Finset.univ.filter (fun c => MajorityPrefers P b c)) ⊆
      Finset.univ.filter (fun c => MajorityPrefers P a c) := by
    intro c hc
    simp only [Finset.mem_insert] at hc
    rcases hc with rfl | hc
    · exact hbmem
    · exact hsub hc
  have hle := Finset.card_le_card hsub2
  rw [Finset.card_insert_of_notMem hbnot] at hle
  omega

open Classical in
/-- Covering weakly decreases the number of pairwise losses: with an odd electorate,
every candidate beating `a` by majority beats `b` by majority, or totality and
covering would exhibit both directions of a majority comparison. -/
private theorem card_losses_le_of_covers {Alt Voter : Type*} [Fintype Alt] [Fintype Voter]
    (P : Profile Alt Voter) (hOdd : Odd (Fintype.card Voter))
    {a b : Alt} (hcov : Covers P a b) :
    (Finset.univ.filter fun c => MajorityPrefers P c a).card ≤
      (Finset.univ.filter fun c => MajorityPrefers P c b).card := by
  simp only [Covers] at hcov
  obtain ⟨hmaj, hcov⟩ := hcov
  apply Finset.card_le_card
  intro c hc
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
  by_contra hncb
  by_cases hcb : c = b
  · rw [hcb] at hc
    exact not_majority_both P a b hmaj hc
  · have hbc : MajorityPrefers P b c :=
      majorityPrefers_of_not P hOdd hcb hncb
    exact not_majority_both P c a hc (hcov c hbc)

/-- Covering strictly increases the Copeland score: with an odd electorate, a covering
alternative has strictly more wins and no more losses. -/
private theorem copelandScore_lt_of_covers {Alt Voter : Type*} [Fintype Alt] [Fintype Voter]
    (P : Profile Alt Voter) (hOdd : Odd (Fintype.card Voter))
    {a b : Alt} (hcov : Covers P a b) :
    copelandScore P b < copelandScore P a := by
  have hW := card_wins_lt_of_covers P hcov
  have hL := card_losses_le_of_covers P hOdd hcov
  unfold copelandScore
  omega

/-- Some alternative attains the maximal Copeland score. -/
private theorem exists_mem_winners_copeland {Alt Voter : Type*} [Fintype Alt] [Nonempty Alt]
    [DecidableEq Alt] [Fintype Voter] (P : Profile Alt Voter) :
    ∃ a : Alt, a ∈ winners (copelandScore P) := by
  obtain ⟨a0⟩ := (inferInstance : Nonempty Alt)
  obtain ⟨a, -, hmax⟩ :=
    Finset.exists_max_image Finset.univ (copelandScore P) ⟨a0, Finset.mem_univ a0⟩
  refine ⟨a, ?_⟩
  simp only [winners, Finset.mem_filter, Finset.mem_univ, true_and]
  exact fun b => hmax b (Finset.mem_univ b)

/-- **The uncovered set of a finite tournament.** For a finite nonempty set of candidates
and an odd finite electorate with strict preferences, the uncovered set is nonempty,
contains every Copeland winner, and each of its members reaches every candidate by a directed
majority path of length at most two (including the zero-length path to itself).

Candidate nonemptiness is explicit because the nonemptiness conclusion requires it.
The strict orders in `Profile` and the odd electorate ensure that pairwise majority is a
tournament. In a tournament, the existing wins-minus-losses `copelandScore` has the same
maximizers as the number of pairwise victories; `winners` includes every tied maximizer.

Sources: N. R. Miller, "A New Solution Set for Tournaments and Majority Voting",
American Journal of Political Science 24(1) (1980); F. Brandt, V. Conitzer, U. Endriss,
J. Lang and A. D. Procaccia (eds.), Handbook of Computational Social Choice,
Cambridge University Press (2016). -/
public theorem uncoveredSet_properties
    {Alt Voter : Type*} [Fintype Alt] [Nonempty Alt] [DecidableEq Alt] [Fintype Voter]
    (P : Profile Alt Voter) (hOdd : Odd (Fintype.card Voter)) :
    (uncoveredSet P).Nonempty ∧
      (∀ a : Alt, a ∈ winners (copelandScore P) → a ∈ uncoveredSet P) ∧
      (∀ a : Alt, a ∈ uncoveredSet P → ∀ b : Alt,
        a = b ∨ MajorityPrefers P a b ∨
          ∃ c : Alt, MajorityPrefers P a c ∧ MajorityPrefers P c b) := by
  have hwin : ∀ a : Alt, a ∈ winners (copelandScore P) → a ∈ uncoveredSet P := by
    intro a ha
    simp only [uncoveredSet, Set.mem_ofPred_eq]
    intro b hcov
    have hlt := copelandScore_lt_of_covers P hOdd hcov
    simp only [winners, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    have hle := ha b
    omega
  refine ⟨?_, hwin, ?_⟩
  · obtain ⟨a, ha⟩ := exists_mem_winners_copeland P
    exact ⟨a, hwin a ha⟩
  · intro a ha b
    by_cases hab : a = b
    · exact Or.inl hab
    · have hmp : MajorityPrefers P a b ∨ MajorityPrefers P b a := by
        by_cases h : MajorityPrefers P a b
        · exact Or.inl h
        · exact Or.inr (majorityPrefers_of_not P hOdd hab h)
      rcases hmp with hmp | hmp
      · exact Or.inr (Or.inl hmp)
      · simp only [uncoveredSet, Set.mem_ofPred_eq] at ha
        have hex : ¬ ∀ c : Alt, MajorityPrefers P a c → MajorityPrefers P b c := by
          intro hall
          exact ha b ⟨hmp, hall⟩
        obtain ⟨c, hc⟩ := not_forall.mp hex
        rw [not_imp] at hc
        obtain ⟨hac, hnbc⟩ := hc
        have hcb : c ≠ b := by
          intro heq
          rw [heq] at hac
          exact not_majority_both P b a hmp hac
        have hcb' : MajorityPrefers P c b :=
          majorityPrefers_of_not P hOdd (Ne.symm hcb) hnbc
        exact Or.inr (Or.inr ⟨c, hac, hcb'⟩)

end MathlibExt.GameTheory.SocialChoice
