/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.SocialChoice.GreedyManipulation
import Mathlib.Data.Fintype.BigOperators

/-!
# Greedy manipulation for Copeland and maximin

Copeland and maximin instances of `greedyManipulation` (Bartholdi, Tovey and Trick): one
manipulator, all other ballots fixed. Copeland is the `copelandScore`, pairwise majority
wins minus losses, where a tied pair counts for neither candidate (not second-order Copeland).
Maximin is the `maximinScore`, the least net preference of a candidate over another one,
defined for at least two candidates.

The trial score of `a` under the manipulator's list `r` is the score of `a` in the profile
with the ballot of `r` added, when `r` is a complete ballot; it is `0` on other lists, which
greedy manipulation never reads when its scan list is complete.

Adding the manipulator's ballot changes the net preference of `a` over another candidate by `1`
or `-1` (`netPreference_addBallot_ballotOfRanking`). When the set of candidates ranked below `a`
shrinks, each of these net preferences can only drop, and both scores are monotone in them, so
both rules are BTT monotone.

## Main results

* `profileScoreTrialScore` and its correctness results: the generic added-ballot trial score
  for a profile score monotone in the net preferences, with BTT monotonicity
  (`bttMonotone_profileScoreTrialScore`) and greedy-manipulation correctness
  (`greedyManipulation_profileScoreTrialScore_sound` and
  `greedyManipulation_profileScoreTrialScore_iff`); the Copeland and maximin results below
  are one-line instances of these.
* `bttMonotone_copeland`, `bttMonotone_maximin`: the Copeland and maximin trial scores are BTT
  monotone.
* `greedyManipulation_copeland_iff`, `greedyManipulation_maximin_iff`: when `enum` lists every
  candidate exactly once, greedy manipulation succeeds if and only if some strict ballot of the
  added voter makes the target a co-winner of the rule;
  `greedyManipulation_copeland_sound` and `greedyManipulation_maximin_sound` say that a returned
  list is such a ballot.
* `maximinScore_eq_two_mul_inf'_card_supporters_sub`: the maximin score is twice the
  least number of voters preferring the candidate to another one, the source's maximin score,
  minus the number of voters, so the two scores have the same winners.

This file states correctness only. It makes no claim about the number of score evaluations or
running time, and it does not assume that the score can be evaluated efficiently.

## References

* J. J. Bartholdi III, C. A. Tovey and M. A. Trick, *The computational difficulty of
  manipulating an election*, Social Choice and Welfare 6 (1989), 227–241, §3,
  pp. 229–230: Algorithm Greedy-Manipulation, Theorem 1, and the Maximin and Copeland's
  method entries in the list of schemes satisfying its conditions.
  <https://www.cs.cmu.edu/~arielpro/15896s15/docs/BTT89.pdf>
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.GameTheory.SocialChoice

open MathlibExt.GameTheory.SocialChoice.ArrowWanted (Profile)

/-! ### Adding the manipulator's ballot -/

/-- Adding the ballot of a complete list `r` raises the net preference of `a` over another
candidate `b` by `1` when `r` lists `a` before `b`, and lowers it by `1` otherwise. -/
theorem netPreference_addBallot_ballotOfRanking {Alt Voter : Type*} [Fintype Alt]
    [Fintype Voter] [DecidableEq Alt] (P : Profile Alt Voter)
    (r : {l : List Alt // IsRanking l}) {a b : Alt} (hab : a ≠ b) :
    netPreference (addBallot P (ballotOfRanking r)) a b =
      netPreference P a b + if r.1.idxOf a < r.1.idxOf b then 1 else -1 := by
  classical
  have hlt : (ballotOfRanking r).lt a b ↔ r.1.idxOf a < r.1.idxOf b := Iff.rfl
  unfold netPreference
  set Q : Profile Alt (Option Voter) := addBallot P (ballotOfRanking r) with hQ
  have hQnone : Q none = ballotOfRanking r := by simp [hQ, addBallot]
  have hQsome : ∀ i : Voter, Q (some i) = P i := fun i => by simp [hQ, addBallot]
  have h1 : (Finset.univ.filter fun o : Option Voter => (Q o).lt a b).card
      = (if (ballotOfRanking r).lt a b then 1 else 0)
        + (Finset.univ.filter fun i : Voter => (P i).lt a b).card := by
    rw [Finset.card_eq_sum_ones, Finset.card_eq_sum_ones, Finset.sum_filter,
      Finset.sum_filter, Fintype.sum_option]
    simp only [hQnone, hQsome]
  have h2 : (Finset.univ.filter fun o : Option Voter => (Q o).lt b a).card
      = (if (ballotOfRanking r).lt b a then 1 else 0)
        + (Finset.univ.filter fun i : Voter => (P i).lt b a).card := by
    rw [Finset.card_eq_sum_ones, Finset.card_eq_sum_ones, Finset.sum_filter,
      Finset.sum_filter, Fintype.sum_option]
    simp only [hQnone, hQsome]
  rw [h1, h2]
  by_cases h : (ballotOfRanking r).lt a b
  · have hnb : ¬ (ballotOfRanking r).lt b a := by
      intro hcon
      exact (ballotOfRanking r).irrefl a ((ballotOfRanking r).trans h hcon)
    rw [ite_eq_left h, ite_eq_right hnb, ite_eq_left (hlt.mp h)]
    omega
  · have hba : (ballotOfRanking r).lt b a :=
      ((ballotOfRanking r).total hab).resolve_left h
    rw [ite_eq_right h, ite_eq_left hba, ite_eq_right (fun hh => h (hlt.mpr hh))]
    omega

/-! ### Generic added-ballot trial score -/

/-- The score of `a` under the profile score `S` once the manipulator casts the list `r`:
`S` of the profile with the ballot of `r` added when `r` is a complete ballot, and `0`
otherwise. -/
noncomputable def profileScoreTrialScore {Alt Voter : Type*} [Fintype Alt] [Fintype Voter]
    [DecidableEq Alt] (S : Profile Alt (Option Voter) → Alt → ℤ)
    (P : Profile Alt Voter) (r : List Alt) (a : Alt) : ℤ :=
  open scoped Classical in
  if h : IsRanking r then S (addBallot P (ballotOfRanking ⟨r, h⟩)) a else 0

/-- On a complete ranking, the trial score is the profile score of the profile
with the manipulator's ballot added. -/
theorem profileScoreTrialScore_eq {Alt Voter : Type*} [Fintype Alt] [Fintype Voter]
    [DecidableEq Alt] (S : Profile Alt (Option Voter) → Alt → ℤ)
    (P : Profile Alt Voter) (r : {l : List Alt // IsRanking l}) (a : Alt) :
    profileScoreTrialScore S P r.1 a = S (addBallot P (ballotOfRanking r)) a := by
  unfold profileScoreTrialScore
  rw [dite_eq_left r.2]

/-- For a complete ranking `r`, `p` co-wins under `profileScoreTrialScore S P` at `r` if and
only if `p` is a co-winner of `S` for `P` with the ballot of `r` added. -/
theorem scoreWinner_profileScoreTrialScore_iff {Alt Voter : Type*} [Fintype Alt]
    [Fintype Voter] [DecidableEq Alt] (S : Profile Alt (Option Voter) → Alt → ℤ)
    (P : Profile Alt Voter) (r : {l : List Alt // IsRanking l}) (p : Alt) :
    ScoreWinner (profileScoreTrialScore S P) p r.1 ↔
      p ∈ winners (S (addBallot P (ballotOfRanking r))) := by
  classical
  unfold ScoreWinner winners
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h b
    rw [← profileScoreTrialScore_eq S P r b, ← profileScoreTrialScore_eq S P r p]
    exact h b
  · intro h b
    rw [profileScoreTrialScore_eq S P r b, profileScoreTrialScore_eq S P r p]
    exact h b

/-- When the set of candidates ranked below `a` grows from `r` to `r'`, every net
preference of `a` can only rise. -/
private theorem netPreference_le_of_belowSet_subset {Alt Voter : Type*} [Fintype Alt]
    [Fintype Voter] [DecidableEq Alt] (P : Profile Alt Voter)
    {r r' : List Alt} (hr : IsRanking r) (hr' : IsRanking r') {a : Alt}
    (hsub : ∀ b : Alt, r.idxOf a < r.idxOf b → r'.idxOf a < r'.idxOf b) (b : Alt) :
    netPreference (addBallot P (ballotOfRanking ⟨r, hr⟩)) a b ≤
      netPreference (addBallot P (ballotOfRanking ⟨r', hr'⟩)) a b := by
  by_cases hab : a = b
  · subst hab
    simp [netPreference_self]
  · have e : netPreference (addBallot P (ballotOfRanking ⟨r, hr⟩)) a b =
        netPreference P a b + (if r.idxOf a < r.idxOf b then (1 : ℤ) else -1) :=
      netPreference_addBallot_ballotOfRanking P ⟨r, hr⟩ hab
    have e' : netPreference (addBallot P (ballotOfRanking ⟨r', hr'⟩)) a b =
        netPreference P a b + (if r'.idxOf a < r'.idxOf b then (1 : ℤ) else -1) :=
      netPreference_addBallot_ballotOfRanking P ⟨r', hr'⟩ hab
    rw [e, e']
    by_cases h : r.idxOf a < r.idxOf b
    · rw [ite_eq_left h, ite_eq_left (hsub b h)]
    · rw [ite_eq_right h]
      by_cases h' : r'.idxOf a < r'.idxOf b
      · rw [ite_eq_left h']
        omega
      · rw [ite_eq_right h']

/-- A profile score monotone in every net preference of `a` has a BTT-monotone trial
score. -/
theorem bttMonotone_profileScoreTrialScore {Alt Voter : Type*} [Fintype Alt] [Fintype Voter]
    [DecidableEq Alt] {S : Profile Alt (Option Voter) → Alt → ℤ}
    (hmono : ∀ Q Q' a, (∀ b, netPreference Q a b ≤ netPreference Q' a b) → S Q a ≤ S Q' a)
    (P : Profile Alt Voter) : BTTMonotone (profileScoreTrialScore S P) := by
  classical
  intro r r' hr hr' a hsub
  have e1 : profileScoreTrialScore S P r a =
      S (addBallot P (ballotOfRanking ⟨r, hr⟩)) a :=
    profileScoreTrialScore_eq S P ⟨r, hr⟩ a
  have e2 : profileScoreTrialScore S P r' a =
      S (addBallot P (ballotOfRanking ⟨r', hr'⟩)) a :=
    profileScoreTrialScore_eq S P ⟨r', hr'⟩ a
  rw [e1, e2]
  exact hmono _ _ a (netPreference_le_of_belowSet_subset P hr hr' hsub)

/-- For a profile score `S` that is monotone in every net preference of each candidate, when
`enum` lists every candidate exactly once, a ballot returned by greedy manipulation makes
the target a co-winner of `S` with that ballot added. -/
theorem greedyManipulation_profileScoreTrialScore_sound {Alt Voter : Type*} [Fintype Alt]
    [Fintype Voter] [DecidableEq Alt] {S : Profile Alt (Option Voter) → Alt → ℤ}
    (hmono : ∀ Q Q' a, (∀ b, netPreference Q a b ≤ netPreference Q' a b) → S Q a ≤ S Q' a)
    {enum : List Alt} (henum : IsRanking enum) (P : Profile Alt Voter)
    {p : Alt} {r : List Alt}
    (hr : greedyManipulation enum p (profileScoreTrialScore S P) = some r) :
    ∃ hr' : IsRanking r,
      p ∈ winners (S (addBallot P (ballotOfRanking ⟨r, hr'⟩))) := by
  obtain ⟨hrank, hwin⟩ :=
    greedyManipulation_sound henum (bttMonotone_profileScoreTrialScore hmono P) hr
  exact ⟨hrank, (scoreWinner_profileScoreTrialScore_iff S P ⟨r, hrank⟩ p).mp hwin⟩

/-- For a profile score `S` that is monotone in every net preference of each candidate, when
`enum` lists every candidate exactly once, greedy manipulation succeeds if and only if some
strict ballot of the added voter makes the target a co-winner by `S`. -/
theorem greedyManipulation_profileScoreTrialScore_iff {Alt Voter : Type*} [Fintype Alt]
    [Fintype Voter] [DecidableEq Alt] {S : Profile Alt (Option Voter) → Alt → ℤ}
    (hmono : ∀ Q Q' a, (∀ b, netPreference Q a b ≤ netPreference Q' a b) → S Q a ≤ S Q' a)
    {enum : List Alt} (henum : IsRanking enum) (P : Profile Alt Voter)
    (p : Alt) :
    (greedyManipulation enum p (profileScoreTrialScore S P)).isSome = true ↔
      ∃ b : MathlibExt.Order.StrictTotalOrder Alt,
        p ∈ winners (S (addBallot P b)) := by
  constructor
  · intro h
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨hrank, hwin⟩ :=
      greedyManipulation_sound henum (bttMonotone_profileScoreTrialScore hmono P) hr
    exact ⟨ballotOfRanking ⟨r, hrank⟩,
      (scoreWinner_profileScoreTrialScore_iff S P ⟨r, hrank⟩ p).mp hwin⟩
  · rintro ⟨b, hb⟩
    obtain ⟨r, hr_eq⟩ := exists_ballotOfRanking_eq b
    have hb' : p ∈ winners (S (addBallot P (ballotOfRanking r))) := by
      rw [hr_eq]
      exact hb
    have hwin : ScoreWinner (profileScoreTrialScore S P) p r.1 :=
      (scoreWinner_profileScoreTrialScore_iff S P r p).mpr hb'
    have h := (greedyManipulation_isSome_iff henum p
      (bttMonotone_profileScoreTrialScore hmono P)).mpr ⟨r.1, r.2, hwin⟩
    exact h

/-! ### Copeland -/

/-- The Copeland score of `a` once the manipulator casts the list `r`: the `copelandScore`
of the profile with the ballot of `r` added when `r` is a complete ballot, and `0` otherwise. -/
noncomputable def copelandTrialScore {Alt Voter : Type*} [Fintype Alt] [Fintype Voter]
    [DecidableEq Alt] (P : Profile Alt Voter) (r : List Alt) (a : Alt) : ℤ :=
  profileScoreTrialScore copelandScore P r a

/-- On a complete ranking, the Copeland trial score is the Copeland score of the profile
with the manipulator's ballot added. -/
theorem copelandTrialScore_eq_copelandScore {Alt Voter : Type*} [Fintype Alt] [Fintype Voter]
    [DecidableEq Alt] (P : Profile Alt Voter) (r : {l : List Alt // IsRanking l}) (a : Alt) :
    copelandTrialScore P r.1 a = copelandScore (addBallot P (ballotOfRanking r)) a :=
  profileScoreTrialScore_eq copelandScore P r a

/-- For a complete ranking `r`, `p` co-wins under `copelandTrialScore P` at `r` if and only
if `p` is a Copeland co-winner of `P` with the ballot of `r` added. -/
theorem scoreWinner_copelandTrialScore_iff {Alt Voter : Type*} [Fintype Alt] [Fintype Voter]
    [DecidableEq Alt] (P : Profile Alt Voter) (r : {l : List Alt // IsRanking l}) (p : Alt) :
    ScoreWinner (copelandTrialScore P) p r.1 ↔
      p ∈ winners (copelandScore (addBallot P (ballotOfRanking r))) :=
  scoreWinner_profileScoreTrialScore_iff copelandScore P r p

/-- Copeland scores are monotone in the net preferences of `a`: rising net preferences can
only add majority wins and remove majority losses. -/
theorem copelandScore_mono_of_netPreference_le {Alt Voter : Type*} [Fintype Alt]
    [Fintype Voter] [DecidableEq Alt] (Q Q' : Profile Alt Voter) (a : Alt)
    (hnet : ∀ b, netPreference Q a b ≤ netPreference Q' a b) :
    copelandScore Q a ≤ copelandScore Q' a := by
  classical
  unfold copelandScore
  have hW : (Finset.univ.filter fun b =>
        CondorcetCycle.MajorityPrefers Q a b).card ≤
      (Finset.univ.filter fun b =>
        CondorcetCycle.MajorityPrefers Q' a b).card := by
    apply Finset.card_le_card
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    rw [majorityPrefers_iff_netPreference_pos] at hb ⊢
    exact lt_of_lt_of_le hb (hnet b)
  have hL : (Finset.univ.filter fun b =>
        CondorcetCycle.MajorityPrefers Q' b a).card ≤
      (Finset.univ.filter fun b =>
        CondorcetCycle.MajorityPrefers Q b a).card := by
    apply Finset.card_le_card
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    rw [majorityPrefers_iff_netPreference_pos] at hb ⊢
    have s1 := netPreference_antisymm Q a b
    have s2 := netPreference_antisymm Q' a b
    have g := hnet b
    omega
  have hWz : ((Finset.univ.filter fun b =>
      CondorcetCycle.MajorityPrefers Q a b).card : ℤ) ≤
      ((Finset.univ.filter fun b =>
        CondorcetCycle.MajorityPrefers Q' a b).card : ℤ) :=
    Nat.cast_le.mpr hW
  have hLz : ((Finset.univ.filter fun b =>
      CondorcetCycle.MajorityPrefers Q' b a).card : ℤ) ≤
      ((Finset.univ.filter fun b =>
        CondorcetCycle.MajorityPrefers Q b a).card : ℤ) :=
    Nat.cast_le.mpr hL
  omega

/-- Copeland scoring is BTT monotone. -/
theorem bttMonotone_copeland {Alt Voter : Type*} [Fintype Alt] [Fintype Voter]
    [DecidableEq Alt] (P : Profile Alt Voter) : BTTMonotone (copelandTrialScore P) :=
  bttMonotone_profileScoreTrialScore copelandScore_mono_of_netPreference_le P

/-- When `enum` lists every candidate exactly once, a ballot returned by greedy manipulation
makes the target a co-winner of the Copeland rule with that ballot added. -/
theorem greedyManipulation_copeland_sound {Alt Voter : Type*} [Fintype Alt] [Fintype Voter]
    [DecidableEq Alt] {enum : List Alt} (henum : IsRanking enum) (P : Profile Alt Voter)
    {p : Alt} {r : List Alt}
    (hr : greedyManipulation enum p (copelandTrialScore P) = some r) :
    ∃ hr' : IsRanking r,
      p ∈ winners (copelandScore (addBallot P (ballotOfRanking ⟨r, hr'⟩))) :=
  greedyManipulation_profileScoreTrialScore_sound copelandScore_mono_of_netPreference_le
    henum P hr

/-- **Copeland.** When `enum` lists every candidate exactly once, greedy manipulation succeeds
if and only if some strict ballot of the added voter makes the target a co-winner by the
`copelandScore`. -/
theorem greedyManipulation_copeland_iff {Alt Voter : Type*} [Fintype Alt] [Fintype Voter]
    [DecidableEq Alt] {enum : List Alt} (henum : IsRanking enum) (P : Profile Alt Voter)
    (p : Alt) :
    (greedyManipulation enum p (copelandTrialScore P)).isSome = true ↔
      ∃ b : MathlibExt.Order.StrictTotalOrder Alt,
        p ∈ winners (copelandScore (addBallot P b)) :=
  greedyManipulation_profileScoreTrialScore_iff copelandScore_mono_of_netPreference_le
    henum P p

/-! ### Maximin -/

/-- **Source score of maximin.** With at least two candidates, the maximin score of `a`,
its least net preference over another candidate, is twice the least number of voters who prefer
`a` to another candidate minus the number of voters. Bartholdi, Tovey and Trick score
maximin by that least number (1989, p. 230); `s ↦ 2 * s - n` is strictly increasing, so
both scores have the same winners. -/
theorem maximinScore_eq_two_mul_inf'_card_supporters_sub {Alt Voter : Type*} [Fintype Alt]
    [Fintype Voter] [DecidableEq Alt] [Nontrivial Alt] (P : Profile Alt Voter) (a : Alt) :
    maximinScore P a =
      2 * (((Finset.univ.erase a).inf' Finset.univ_nontrivial.erase_nonempty
        fun b => (CondorcetCycle.supporters P a b).card : ℕ) : ℤ) - Fintype.card Voter := by
  classical
  have hnet : ∀ b : Alt, b ≠ a →
      netPreference P a b =
        2 * ((CondorcetCycle.supporters P a b).card : ℤ) - Fintype.card Voter := by
    intro b hb
    have hsupp1 : CondorcetCycle.supporters P a b =
        Finset.univ.filter (fun i => (P i).lt a b) := by
      ext i
      simp only [CondorcetCycle.supporters, Finset.mem_filter, Finset.mem_univ,
        true_and]
    have hsupp2 : CondorcetCycle.supporters P b a =
        Finset.univ.filter (fun i => (P i).lt b a) := by
      ext i
      simp only [CondorcetCycle.supporters, Finset.mem_filter, Finset.mem_univ,
        true_and]
    have hiff : ∀ i ∈ (Finset.univ : Finset Voter),
        ¬ (P i).lt a b ↔ (P i).lt b a := by
      intro i _
      constructor
      · intro h
        rcases (P i).total hb with h' | h'
        · exact h'
        · exact absurd h' h
      · intro h1 h2
        exact (P i).irrefl a ((P i).trans h2 h1)
    have hneg : {x ∈ (Finset.univ : Finset Voter) | ¬ (fun i => (P i).lt a b) x} =
        Finset.univ.filter fun i => (P i).lt b a :=
      Finset.filter_congr hiff
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset Voter)) (fun i => (P i).lt a b)
    rw [hneg, Finset.card_univ] at hsum
    unfold netPreference
    rw [← hsupp1, ← hsupp2] at hsum ⊢
    omega
  unfold maximinScore
  apply le_antisymm
  · obtain ⟨b₀, hb₀, heq⟩ := Finset.exists_mem_eq_inf'
      (Finset.univ_nontrivial.erase_nonempty : (Finset.univ.erase a).Nonempty)
      (fun b => (CondorcetCycle.supporters P a b).card)
    have hb₀ne : b₀ ≠ a := (Finset.mem_erase.mp hb₀).1
    have heq' : (Finset.univ.erase a).inf' Finset.univ_nontrivial.erase_nonempty
        (fun b => (CondorcetCycle.supporters P a b).card) =
        (CondorcetCycle.supporters P a b₀).card := heq
    rw [heq', ← hnet b₀ hb₀ne]
    exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨b₀, hb₀, rfl⟩)
  · obtain ⟨b₁, hb₁, heq₁⟩ := Finset.mem_image.mp
      (Finset.min'_mem ((Finset.univ.erase a).image (netPreference P a)) _)
    have hb₁ne : b₁ ≠ a := (Finset.mem_erase.mp hb₁).1
    rw [← heq₁, hnet b₁ hb₁ne]
    have hle : (Finset.univ.erase a).inf' Finset.univ_nontrivial.erase_nonempty
        (fun b => (CondorcetCycle.supporters P a b).card) ≤
        (CondorcetCycle.supporters P a b₁).card :=
      Finset.inf'_le _ hb₁
    have hlez : ((((Finset.univ.erase a).inf' Finset.univ_nontrivial.erase_nonempty
        (fun b => (CondorcetCycle.supporters P a b).card) : ℕ)) : ℤ) ≤
        (((CondorcetCycle.supporters P a b₁).card : ℕ) : ℤ) :=
      Nat.cast_le.mpr hle
    omega

/-- The maximin score of `a` once the manipulator casts the list `r`: the `maximinScore`
of the profile with the ballot of `r` added when `r` is a complete ballot, and `0` otherwise. -/
noncomputable def maximinTrialScore {Alt Voter : Type*} [Fintype Alt] [Fintype Voter]
    [DecidableEq Alt] [Nontrivial Alt] (P : Profile Alt Voter) (r : List Alt) (a : Alt) : ℤ :=
  profileScoreTrialScore maximinScore P r a

/-- On a complete ranking, the maximin trial score is the maximin score of the profile
with the manipulator's ballot added. -/
theorem maximinTrialScore_eq_maximinScore {Alt Voter : Type*} [Fintype Alt] [Fintype Voter]
    [DecidableEq Alt] [Nontrivial Alt] (P : Profile Alt Voter)
    (r : {l : List Alt // IsRanking l}) (a : Alt) :
    maximinTrialScore P r.1 a = maximinScore (addBallot P (ballotOfRanking r)) a :=
  profileScoreTrialScore_eq maximinScore P r a

/-- With at least two candidates, for a complete ranking `r`, `p` co-wins under
`maximinTrialScore P` at `r` if and only if `p` is a maximin co-winner of `P` with the ballot
of `r` added. -/
theorem scoreWinner_maximinTrialScore_iff {Alt Voter : Type*} [Fintype Alt] [Fintype Voter]
    [DecidableEq Alt] [Nontrivial Alt] (P : Profile Alt Voter)
    (r : {l : List Alt // IsRanking l}) (p : Alt) :
    ScoreWinner (maximinTrialScore P) p r.1 ↔
      p ∈ winners (maximinScore (addBallot P (ballotOfRanking r))) :=
  scoreWinner_profileScoreTrialScore_iff maximinScore P r p

/-- Maximin scores are monotone in the net preferences of `a`: rising net preferences can
only raise the least one. -/
theorem maximinScore_mono_of_netPreference_le {Alt Voter : Type*} [Fintype Alt]
    [Fintype Voter] [DecidableEq Alt] [Nontrivial Alt] (Q Q' : Profile Alt Voter) (a : Alt)
    (hnet : ∀ b, netPreference Q a b ≤ netPreference Q' a b) :
    maximinScore Q a ≤ maximinScore Q' a := by
  classical
  unfold maximinScore
  refine Finset.le_min' _ _ _ (fun y hy => ?_)
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
  exact le_trans (Finset.min'_le _ _
    (Finset.mem_image.mpr ⟨b, hb, rfl⟩)) (hnet b)

/-- Maximin scoring is BTT monotone. -/
theorem bttMonotone_maximin {Alt Voter : Type*} [Fintype Alt] [Fintype Voter]
    [DecidableEq Alt] [Nontrivial Alt] (P : Profile Alt Voter) :
    BTTMonotone (maximinTrialScore P) :=
  bttMonotone_profileScoreTrialScore maximinScore_mono_of_netPreference_le P

/-- When `enum` lists every candidate exactly once, a ballot returned by greedy manipulation
makes the target a co-winner of the maximin rule with that ballot added. -/
theorem greedyManipulation_maximin_sound {Alt Voter : Type*} [Fintype Alt] [Fintype Voter]
    [DecidableEq Alt] [Nontrivial Alt] {enum : List Alt} (henum : IsRanking enum)
    (P : Profile Alt Voter) {p : Alt} {r : List Alt}
    (hr : greedyManipulation enum p (maximinTrialScore P) = some r) :
    ∃ hr' : IsRanking r,
      p ∈ winners (maximinScore (addBallot P (ballotOfRanking ⟨r, hr'⟩))) :=
  greedyManipulation_profileScoreTrialScore_sound maximinScore_mono_of_netPreference_le
    henum P hr

/-- **Maximin.** With at least two candidates and an `enum` listing every candidate exactly once,
greedy manipulation succeeds if and only if some strict ballot of the added voter makes the
target a co-winner by the `maximinScore`. -/
theorem greedyManipulation_maximin_iff {Alt Voter : Type*} [Fintype Alt] [Fintype Voter]
    [DecidableEq Alt] [Nontrivial Alt] {enum : List Alt} (henum : IsRanking enum)
    (P : Profile Alt Voter) (p : Alt) :
    (greedyManipulation enum p (maximinTrialScore P)).isSome = true ↔
      ∃ b : MathlibExt.Order.StrictTotalOrder Alt,
        p ∈ winners (maximinScore (addBallot P b)) :=
  greedyManipulation_profileScoreTrialScore_iff maximinScore_mono_of_netPreference_le
    henum P p

end MathlibExt.GameTheory.SocialChoice
