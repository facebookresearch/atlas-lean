/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.GameTheory.SocialChoice.CyclicRankAggregation
public import MathlibExt.GameTheory.SocialChoice.GibbardSatterthwaite
public import MathlibExt.GameTheory.SocialChoice.GreedyManipulation
public import MathlibExt.GameTheory.SocialChoice.ElectionControlPredicates
import Mathlib.Tactic.FinCases

/-!
# Course exercises: unilateral manipulation of plurality and greedy Borda manipulation

Checked solutions for two exercises of the social choice and rank aggregation course, run against
the library objects. Alternatives are `A = 0`, `B = 1`, `C = 2`; ballots are the hand-written
labeled rankings `Label.order` of `CyclicRankAggregation`, so every computation is a `decide`
over rank vectors after a bridge lemma, never over the classical filters themselves.

* Exercise 9.1. `pluralityAlpha` is plurality with ties broken alphabetically, a resolute
  `SocialChoiceFunction` of three labeled voters; `alphaPick_spec` and `tieBreak_winners_eq`
  show that it returns the alphabetically first member of the library winner set. At the
  profile `ABC`, `BAC`, `CBA` it elects `A` (`sincere_outcome`).
  `beneficial_report_iff` names every beneficial unilateral report: voter `2` (the third voter,
  sincere `CBA`) gains exactly by reporting `BCA` or `BAC`, which elects `B`; voters `0` and `1`
  have no beneficial report (`manipulator_iff`). Hence the rule is not strategy-proof in the sense
  of the Gibbard–Satterthwaite development (`not_isStrategyProof_pluralityAlpha`). The winner
  set it breaks ties in is the canonical one: at every profile, of any finite types,
  `ElectionControl.pluralityRule` on all candidates and all voters returns
  `winners (scoringScore pluralityVec P)` (`winnersOn_pluralityRule_univ`), so
  `pluralityAlpha` is the alphabetical tie-break of the canonical plurality winner set
  (`pluralityAlpha_canonical`).
* Exercise 11.1. One other voter casts `ABC`; the manipulator targets `C` under Borda with the
  library greedy algorithm, scanning `A, B, C`. The run returns `CBA`
  (`greedyManipulation_eq`); the two trials of the second slot are `CAB`, rejected because `A`
  scores `3 > 2`, and `CBA`, accepted because `B` scores `2 ≤ 2` (`greedy_trials`). The ballot
  `CBA` makes `C` a co-winner in a three-way tie at `2` (`cba_borda_tie`), consistent with the
  library correctness theorem `greedyManipulation_borda_iff` (`exists_coWinner_ballot`). No ballot
  makes `C` the unique Borda winner (`not_unique_winner`), so the co-winner question and the
  unique-winner question have different answers on this instance.
-/

set_option autoImplicit false

namespace MathlibExtTest.GameTheory.SocialChoice.CourseStrategicExercises

open MathlibExt.GameTheory.SocialChoice
open MathlibExt.GameTheory.SocialChoice.ArrowWanted (Profile)
open MathlibExt.GameTheory.SocialChoice.GibbardSatterthwaiteWanted
  (SocialChoiceFunction IsStrategyProof)
open MathlibExtTest.GameTheory.SocialChoice.CyclicRankAggregation
open MathlibExt.GameTheory.SocialChoice.ElectionControl (pluralityRule winnersOn mem_winnersOn_iff)

@[expose] public section

/-- Strict rankings of the three alternatives `A = 0`, `B = 1`, `C = 2`. -/
local notation "Ranking3" => MathlibExt.Order.StrictTotalOrder (Fin 3)

/-! ## Shared helpers -/

/-- Membership in the library winner set of an integer score. -/
theorem mem_winners_iff {α : Type*} [Fintype α] [DecidableEq α] (s : α → ℤ) (a : α) :
    a ∈ winners s ↔ ∀ b, s b ≤ s a := by
  simp [winners]

/-- The winner set is `{p}` exactly when `p` scores strictly more than every other
alternative. -/
theorem winners_eq_singleton_iff {α : Type*} [Fintype α] [DecidableEq α] (s : α → ℤ) (p : α) :
    winners s = {p} ↔ ∀ a, a ≠ p → s a < s p := by
  constructor
  · intro h a ha
    have hp : ∀ b, s b ≤ s p := (mem_winners_iff s p).mp (h ▸ Finset.mem_singleton_self p)
    by_contra hlt
    have hmem : a ∈ winners s :=
      (mem_winners_iff s a).mpr fun b => (hp b).trans (not_lt.mp hlt)
    rw [h, Finset.mem_singleton] at hmem
    exact ha hmem
  · intro h
    ext a
    rw [mem_winners_iff, Finset.mem_singleton]
    constructor
    · intro ha
      by_contra hne
      exact absurd (ha p) (not_le.mpr (h a hne))
    · rintro rfl b
      by_cases hb : b = a
      · rw [hb]
      · exact (h b hb).le

/-- The profile whose voter `i` casts the labeled ranking `L i`. -/
def labelProfile {V : Type*} (L : V → Label) : Profile (Fin 3) V :=
  fun i => (L i).order

theorem labelProfile_lt {V : Type*} (L : V → Label) (i : V) (a b : Fin 3) :
    (labelProfile L i).lt a b ↔ (L i).rank a < (L i).rank b :=
  Iff.rfl

/-- Changing one voter's ballot of a labeled profile gives the labeled profile with that label
changed. -/
theorem update_labelProfile {V : Type*} [DecidableEq V] (L : V → Label) (i : V) (l : Label) :
    Function.update (labelProfile L) i l.order = labelProfile (Function.update L i l) := by
  funext j
  by_cases h : j = i
  · subst h
    simp [labelProfile]
  · simp [labelProfile, Function.update_of_ne h]

/-! ## Exercise 9.1: plurality with an alphabetical tie-break -/

/-- The alphabetically first alternative of maximal score, in the order `A, B, C`. -/
def alphaPick (s : Fin 3 → ℤ) : Fin 3 :=
  if ∀ b, s b ≤ s 0 then 0 else if ∀ b, s b ≤ s 1 then 1 else 2

/-- `alphaPick s` is a member of the library winner set, and no member comes earlier in the
order `A, B, C`. -/
theorem alphaPick_spec (s : Fin 3 → ℤ) :
    alphaPick s ∈ winners s ∧ ∀ a ∈ winners s, (alphaPick s).val ≤ a.val := by
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ s Finset.univ_nonempty
  simp only [mem_winners_iff]
  unfold alphaPick
  split_ifs with h0 h1
  · exact ⟨h0, fun a _ => Nat.zero_le _⟩
  · refine ⟨h1, fun a ha => ?_⟩
    fin_cases a
    · exact absurd ha h0
    · exact le_rfl
    · decide
  · have h2 : ∀ b, s b ≤ s 2 := by
      fin_cases m
      · exact absurd (fun b => hm b (Finset.mem_univ b)) h0
      · exact absurd (fun b => hm b (Finset.mem_univ b)) h1
      · exact fun b => hm b (Finset.mem_univ b)
    refine ⟨h2, fun a ha => ?_⟩
    fin_cases a
    · exact absurd ha h0
    · exact absurd ha h1
    · exact le_rfl

/-- The alphabetical pick is the fixed tie-break `tieBreak stdPrio` of `CyclicRankAggregation`
applied to the winner set. -/
theorem tieBreak_winners_eq (s : Fin 3 → ℤ) : tieBreak stdPrio (winners s) = {alphaPick s} := by
  obtain ⟨hmem, hle⟩ := alphaPick_spec s
  ext a
  unfold tieBreak stdPrio
  rw [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨ha, hmin⟩
    exact Fin.ext (le_antisymm (hmin _ hmem) (hle a ha))
  · rintro rfl
    exact ⟨hmem, hle⟩

/-- Plurality with ties broken alphabetically, as a resolute social choice function of three
labeled voters. -/
noncomputable def pluralityAlpha : SocialChoiceFunction (Fin 3) (Fin 3) :=
  fun P => alphaPick (scoringScore pluralityVec P)

/-- On a labeled profile, `pluralityAlpha` is a computable count over rank vectors. -/
theorem pluralityAlpha_labelProfile (L : Fin 3 → Label) :
    pluralityAlpha (labelProfile L) = alphaPick fun a =>
      ∑ j, pluralityVec (Finset.univ.filter fun b => (L j).rank b < (L j).rank a).card := by
  unfold pluralityAlpha
  rw [scoringScore_eq_rank (ρ := fun j => (L j).rank) (labelProfile_lt L)]

/-- Restricting a ballot to all candidates does not change ranks. -/
theorem rankAbove_restrictOrder_univ {Alt : Type*} [Fintype Alt] [DecidableEq Alt]
    (r : MathlibExt.Order.StrictTotalOrder Alt) (a : {a // a ∈ (Finset.univ : Finset Alt)}) :
    rankAbove (restrictOrder r Finset.univ) a = rankAbove r a.1 := by
  unfold rankAbove
  refine Finset.card_bij (fun b _ => b.1) ?_ ?_ ?_
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    exact hb
  · intro b₁ _ b₂ _ h
    exact Subtype.ext h
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    exact ⟨⟨b, Finset.mem_univ b⟩, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hb, rfl⟩

/-- Positional scores are unchanged by viewing all candidates and all voters as subtypes. -/
theorem scoringScore_restrict_univ {Alt Voter : Type*} [Fintype Alt] [Fintype Voter]
    [DecidableEq Alt] (w : ℕ → ℤ) (P : Profile Alt Voter)
    (a : {a // a ∈ (Finset.univ : Finset Alt)}) :
    scoringScore w (fun i : {i // i ∈ (Finset.univ : Finset Voter)} =>
        restrictOrder (P i.1) Finset.univ) a = scoringScore w P a.1 := by
  unfold scoringScore
  simp only [rankAbove_restrictOrder_univ]
  exact Fintype.sum_equiv (Equiv.subtypeUnivEquiv Finset.mem_univ) _ _ fun _ => rfl

/-- **Canonical plurality.** At every profile, the library plurality rule on all candidates and
all voters returns the winner set of `scoringScore pluralityVec`. -/
theorem winnersOn_pluralityRule_univ {Alt Voter : Type*} [Fintype Alt] [Fintype Voter]
    [DecidableEq Alt] (P : Profile Alt Voter) :
    winnersOn pluralityRule P Finset.univ Finset.univ = winners (scoringScore pluralityVec P) := by
  ext a
  refine (mem_winnersOn_iff pluralityRule P Finset.univ Finset.univ
    ⟨a, Finset.mem_univ a⟩).trans ?_
  simp only [pluralityRule, mem_winners_iff, scoringScore_restrict_univ]
  exact ⟨fun h b => h ⟨b, Finset.mem_univ b⟩, fun h b => h b.1⟩

/-- `pluralityAlpha` is the alphabetical tie-break of the canonical plurality winner set, at
every profile. -/
theorem pluralityAlpha_canonical (P : Profile (Fin 3) (Fin 3)) :
    pluralityAlpha P ∈ winnersOn pluralityRule P Finset.univ Finset.univ ∧
      tieBreak stdPrio (winnersOn pluralityRule P Finset.univ Finset.univ) =
        {pluralityAlpha P} := by
  rw [winnersOn_pluralityRule_univ]
  exact ⟨(alphaPick_spec _).1, tieBreak_winners_eq _⟩

/-- The ballots of the exercise: voter `0` casts `ABC`, voter `1` casts `BAC`, voter `2` casts
`CBA`. -/
def sincereLabel : Fin 3 → Label := ![.ABC, .BAC, .CBA]

/-- The sincere profile `ABC`, `BAC`, `CBA`. -/
def sincere : Profile (Fin 3) (Fin 3) := labelProfile sincereLabel

/-- Each alternative has one first place, and the tie-break elects `A`. -/
theorem sincere_outcome :
    scoringScore pluralityVec sincere = (fun _ => 1) ∧ pluralityAlpha sincere = 0 := by
  refine ⟨?_, ?_⟩
  · rw [sincere, scoringScore_eq_rank (ρ := fun j => (sincereLabel j).rank)
      (labelProfile_lt sincereLabel)]
    funext a
    revert a
    decide
  · rw [sincere, pluralityAlpha_labelProfile]
    decide

/-- Voter `i` gains, by its true ranking, from replacing its ballot with the labeled ranking `l`
exactly when `i` is voter `2` and `l` is `BCA` or `BAC`. -/
theorem gain_iff_label (i : Fin 3) (l : Label) :
    (sincereLabel i).order.lt (pluralityAlpha (labelProfile (Function.update sincereLabel i l)))
        (pluralityAlpha (labelProfile sincereLabel)) ↔
      i = 2 ∧ (l = .BCA ∨ l = .BAC) := by
  rw [pluralityAlpha_labelProfile, pluralityAlpha_labelProfile, Label.order_lt]
  revert i l
  decide

/-- **Exercise 9.1, every beneficial unilateral report.** Over all strict rankings `r` of the
three alternatives, voter `i` obtains an outcome that its true ranking prefers by reporting `r`,
with the other two ballots fixed, exactly when `i = 2` (sincere `CBA`) and `r` is `BCA` or
`BAC`. -/
theorem beneficial_report_iff (i : Fin 3) (r : Ranking3) :
    (sincere i).lt (pluralityAlpha (Function.update sincere i r)) (pluralityAlpha sincere) ↔
      i = 2 ∧ (r = Label.BCA.order ∨ r = Label.BAC.order) := by
  obtain ⟨l, rfl⟩ := exists_label r
  rw [sincere, update_labelProfile]
  exact (gain_iff_label i l).trans (by simp only [order_injective.eq_iff])

/-- Both beneficial reports of voter `2` elect `B`, which `CBA` ranks above `A`. -/
theorem manipulated_outcomes :
    pluralityAlpha (Function.update sincere 2 Label.BCA.order) = 1 ∧
      pluralityAlpha (Function.update sincere 2 Label.BAC.order) = 1 := by
  rw [sincere, update_labelProfile, update_labelProfile, pluralityAlpha_labelProfile,
    pluralityAlpha_labelProfile]
  decide

/-- **Exercise 9.1, the manipulators.** Voter `2` is the only voter with a beneficial unilateral
report; voters `0` and `1` have none. -/
theorem manipulator_iff (i : Fin 3) :
    (∃ r : Ranking3,
        (sincere i).lt (pluralityAlpha (Function.update sincere i r)) (pluralityAlpha sincere)) ↔
      i = 2 := by
  constructor
  · rintro ⟨r, h⟩
    exact ((beneficial_report_iff i r).mp h).1
  · rintro rfl
    exact ⟨Label.BCA.order, (beneficial_report_iff 2 _).mpr ⟨rfl, Or.inl rfl⟩⟩

/-- Plurality with an alphabetical tie-break is not strategy-proof. -/
theorem not_isStrategyProof_pluralityAlpha : ¬ IsStrategyProof pluralityAlpha := by
  intro h
  exact h sincere 2 (Function.update sincere 2 Label.BCA.order)
    (fun j hj => (Function.update_of_ne hj _ _).symm)
    ((beneficial_report_iff 2 _).mpr ⟨rfl, Or.inl rfl⟩)

/-! ## Exercise 11.1: greedy Borda manipulation for `C` against one `ABC` voter -/

/-- The Borda vector of the library statement `greedyManipulation_borda_iff`. -/
def bordaW : ℕ → ℤ := fun k => (Fintype.card (Fin 3) : ℤ) - 1 - k

/-- One other voter, casting `ABC`. -/
def oneABC : Profile (Fin 3) (Fin 1) := labelProfile fun _ => .ABC

/-- The trial score of the greedy algorithm, as a computable function. -/
theorem trialScore_eq :
    positionalTrialScore bordaW oneABC = fun r a =>
      (∑ _j : Fin 1, bordaW (Finset.univ.filter fun b =>
          Label.ABC.rank b < Label.ABC.rank a).card) + bordaW (r.idxOf a) := by
  funext r a
  unfold positionalTrialScore
  rw [oneABC, scoringScore_eq_rank (ρ := fun _ => Label.ABC.rank)
    (labelProfile_lt fun _ => Label.ABC)]

/-- **The run.** Scanning `A, B, C` with target `C`, greedy manipulation returns `CBA`. -/
theorem greedyManipulation_eq :
    greedyManipulation [0, 1, 2] 2 (positionalTrialScore bordaW oneABC) = some [2, 1, 0] := by
  rw [trialScore_eq]
  decide

/-- **The trials.** The target's score is read on `CAB` and is `2`. In the second slot `A` is
tried first, on `CAB`, and scores `3 > 2`; then `B`, on `CBA`, scores `2 ≤ 2`. -/
theorem greedy_trials :
    positionalTrialScore bordaW oneABC [2, 0, 1] 2 = 2 ∧
      positionalTrialScore bordaW oneABC [2, 0, 1] 0 = 3 ∧
      positionalTrialScore bordaW oneABC [2, 1, 0] 1 = 2 := by
  rw [trialScore_eq]
  decide

/-- The rank vectors of `oneABC` with the manipulator's ballot `l` added. -/
def addedRank (l : Label) : Option (Fin 1) → Fin 3 → ℕ :=
  fun o => o.elim l.rank fun _ => Label.ABC.rank

theorem addBallot_lt (l : Label) :
    ∀ (o : Option (Fin 1)) (a b : Fin 3),
      (addBallot oneABC l.order o).lt a b ↔ addedRank l o a < addedRank l o b := by
  rintro (_ | _) a b <;> rfl

/-- Borda scores once the manipulator casts `l`, as a computable count. -/
theorem bordaScore_added (l : Label) (a : Fin 3) :
    bordaScore (addBallot oneABC l.order) a =
      ∑ o, (Finset.univ.filter fun b => addedRank l o a < addedRank l o b).card :=
  bordaScore_eq_rank (addBallot_lt l) a

/-- **Co-winner.** With the ballot `CBA` every alternative scores `2`, so `C` is a co-winner of
a three-way tie. -/
theorem cba_borda_tie :
    (∀ a, bordaScore (addBallot oneABC Label.CBA.order) a = 2) ∧
      winners (fun a => (bordaScore (addBallot oneABC Label.CBA.order) a : ℤ)) =
        Finset.univ := by
  have h : ∀ a, bordaScore (addBallot oneABC Label.CBA.order) a = 2 := by
    intro a
    rw [bordaScore_added]
    revert a
    decide
  refine ⟨h, ?_⟩
  have hc : (fun a => (bordaScore (addBallot oneABC Label.CBA.order) a : ℤ)) = fun _ => 2 :=
    funext fun a => by rw [h]; rfl
  rw [hc, winners_const_fin3]

/-- The returned ballot is a complete ranking whose strict ballot is `CBA`. -/
theorem greedy_ballot_eq :
    ∃ h : IsRanking [(2 : Fin 3), 1, 0], ballotOfRanking ⟨[2, 1, 0], h⟩ = Label.CBA.order :=
  ⟨⟨by decide, by decide⟩, ranking_eq_of_rank_iff (fun _ _ => Iff.rfl) (Label.order_lt _)
    (by decide)⟩

/-- The success of the run, read through the library correctness theorem, yields a co-winning
ballot of the added voter. -/
theorem exists_coWinner_ballot :
    ∃ b : Ranking3, (2 : Fin 3) ∈ winners (fun a => (bordaScore (addBallot oneABC b) a : ℤ)) :=
  (greedyManipulation_borda_iff (enum := [0, 1, 2]) ⟨by decide, by decide⟩ oneABC 2).mp
    (by rw [show (fun k : ℕ => (Fintype.card (Fin 3) : ℤ) - 1 - k) = bordaW from rfl,
      greedyManipulation_eq]; rfl)

/-- **Never the unique winner.** For every strict ballot of the manipulator, `C` is not the
unique Borda winner. -/
theorem not_unique_winner (b : Ranking3) :
    winners (fun a => (bordaScore (addBallot oneABC b) a : ℤ)) ≠ {2} := by
  obtain ⟨l, rfl⟩ := exists_label b
  rw [Ne, winners_eq_singleton_iff]
  simp only [bordaScore_added]
  revert l
  decide

end

end MathlibExtTest.GameTheory.SocialChoice.CourseStrategicExercises
