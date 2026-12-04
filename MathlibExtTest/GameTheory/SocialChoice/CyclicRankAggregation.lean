/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SocialChoice.VotingRules
public import MathlibExt.GameTheory.SocialChoice.ElectionControlPredicates
public import MathlibExt.GameTheory.Matching.StableMechanism
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases

/-!
# Worked capstone: rank aggregation on the three-voter Condorcet cycle

Exercises for weeks 2, 3 and 14 of the social choice and rank aggregation course, run against
the library objects themselves:

* `MathlibExt.GameTheory.SocialChoice.CondorcetCycle`: the profile `condorcetProfile` (voters
  ranking `ABC`, `BCA`, `CAB`, with `A = 0`, `B = 1`, `C = 2`), `supporters`,
  `MajorityPrefers`, `IsMajorityCycle` and the counts `condorcet_card01`, `condorcet_card10`;
* `MathlibExt.GameTheory.SocialChoice` (module `VotingRules`): `netPreference`,
  `majorityPrefers_iff_netPreference_pos`, `netPreference_antisymm`, `rankAbove`,
  `scoringScore`, `scoringScore_bordaVector`, `copelandScore`, `winners`, `kendallTau`,
  `kemenyScore` and `IsKemenyRanking`; `bordaScore` (module `Black`);
* `MathlibExt.GameTheory.SocialChoice.ElectionControl.pluralityRule` and
  `MathlibExt.GameTheory.Matching.StableMechanism.rankOrder`.

The library scores filter with classical decidability, so `decide` cannot evaluate them.
Every ballot here is instead built from a rank vector with `rankOrder`, whose relation is the
computable `ρ a < ρ b`. The extensional bridges `supporters_eq_rank`, `majorityPrefers_iff_rank`,
`netPreference_eq_rank`, `rankAbove_eq_rank`, `scoringScore_eq_rank`, `bordaScore_eq_rank`,
`copelandScore_eq_rank`, `kendallTau_eq_rank` and `fixtureAgreement_eq_rank` rewrite each score
into a count over rank vectors, which the kernel evaluates. The six labeled rankings of `Fin 3`
(`Label.order`) are written out by hand as fixtures and checked against the profile
(`condorcetProfile_eq_labels`), not derived from `CondorcetCycle.crank`.

* Week 2: all six pairwise supporter counts (2 against 1 in each direction, including the
  reverse count `C` over `B` that the library module does not state), the margins, and an even
  two-voter split with zero margin and no majority either way.
* Week 3: plurality, Borda and Copeland all tie the three alternatives on the cycle
  (`cycle_winners`), and each alternative tops one Kemeny optimum (`cycle_kemeny_tops`). A
  fixed tie-break (`tieBreak`) selects `A`, or `C` under the reversed priority
  (`cycle_tieBreak`). The cycle's symmetry rotates the alternatives and the voters together
  (`cycle_rotation_invariant`, `relabel_rot_condorcetProfile`), so a rule that is both
  anonymous and neutral (`Anonymous3`, `Neutral3`) returns no alternative or all three there
  (`anonymous_neutral_cycle`). The winner sets pass; a tie-break after Copeland returns one
  alternative for every injective priority, so it is not both
  (`tieBreak_copeland_not_anonymous_neutral`).
* Week 14: every strict ranking of `Fin 3` is one of six labeled orders (`exists_label`,
  `order_injective`, `card_ranking3`). Their Kemeny scores are `4, 5, 5, 4, 4, 5`
  (`cycle_kemenyScore_eq_table`) and their direct pairwise agreements with the profile,
  `fixtureProfileAgreement`, are `5, 4, 4, 5, 5, 4` out of `3 * choose 3 2 = 9`
  (`cycle_agreement_eq_table`), in the lexicographic order `ABC, ACB, BAC, BCA, CAB, CBA`.
  The optima are exactly `ABC`, `BCA`, `CAB` (`cycle_isKemenyRanking_iff`). The
  lexicographically least optimum is `ABC` (top `A`); reversing the priority of the
  alternatives selects `CAB` (top `C`), while the scores and margins stay the same
  (`kemenySelect_eq`, `kemenySelect_spec`, `tieBreak_changes_selection_only`). For every
  injective priority `π : Fin 3 → ℕ`, with no bound on its values, `lexKey` is Mathlib's
  lexicographic order on the priority-mapped words (`lexKey_le_iff`), the selection is the
  single optimum whose top has the least priority (`mem_kemenySelect_iff_top`,
  `kemenySelect_singleton`), and that top is the week 3 tie-break of the Copeland winners
  (`kemenySelect_top_eq_tieBreak`).

This one profile proves only that pairwise majority can be intransitive, so it is not a
strict ranking here (`cycle_majority_not_ranking`). Arrow's theorem is a different, universal
claim: over the unrestricted domain of strict rankings, with at least three alternatives and a
finite nonempty electorate, every social welfare function satisfying Pareto and independence of
irrelevant alternatives is a dictatorship.

`fixtureAgreement` and `fixtureProfileAgreement` are test fixtures counted directly from the
pairs on which two rankings agree; they are not defined from `kendallTau`, and the sum with the
Kemeny score is proved (`cycle_agreement_add_kemenyScore`), not assumed.
-/

set_option autoImplicit false

namespace MathlibExtTest.GameTheory.SocialChoice.CyclicRankAggregation

open MathlibExt.GameTheory.SocialChoice
open MathlibExt.GameTheory.SocialChoice.ArrowWanted (Profile)
open MathlibExt.GameTheory.SocialChoice.CondorcetCycle
open MathlibExt.GameTheory.SocialChoice.ElectionControl (pluralityRule)
open MathlibExt.GameTheory.Matching.StableMechanism (rankOrder)

@[expose] public section

/-- Strict rankings of the three alternatives `A = 0`, `B = 1`, `C = 2`. -/
local notation "Ranking3" => MathlibExt.Order.StrictTotalOrder (Fin 3)

/-! ## Rank-vector bridges -/

/-- `Finset.filter_congr` on `Finset.univ`, with the source instance taken by unification.

The library scores filter by predicates such as `fun i => (P i).lt a b` under
`open Classical`, so their `DecidablePred` instance is classical and cannot be synthesized
here; `Finset.filter_congr` itself fails with "failed to synthesize DecidablePred" when used
directly (it synthesizes both instances). Taking the source instance as an implicit argument
lets `rw` read it off the goal, while the target instance (`Nat` comparisons) is the
computable one that `decide` evaluates. -/
theorem filter_univ_congr_rank {α : Type*} [Fintype α] {p q : α → Prop} {_ : DecidablePred p}
    [DecidablePred q] (h : ∀ x, p x ↔ q x) :
    Finset.univ.filter p = Finset.univ.filter q :=
  Finset.filter_congr fun x _ => h x

/-- The profile whose voter `i` ranks the alternatives by the rank vector `ρ i`
(rank `0` is the top). -/
def ofRanks {V : Type*} (ρ : V → Fin 3 → ℕ) (hρ : ∀ i, Function.Injective (ρ i)) :
    Profile (Fin 3) V :=
  fun i => rankOrder (ρ i) (hρ i)

/-- Number of voters ranking `a` above `b` under the rank vectors `ρ`. -/
def rankCount {V : Type*} [Fintype V] (ρ : V → Fin 3 → ℕ) (a b : Fin 3) : ℕ :=
  (Finset.univ.filter fun i => ρ i a < ρ i b).card

/-- Ordered pairs ranked one way by `ρ` and the other way by `σ`. -/
def kdVec (ρ σ : Fin 3 → ℕ) : ℕ :=
  ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin 3 × Fin 3 => ρ p.1 < ρ p.2 ∧ σ p.2 < σ p.1).card

/-- Ordered pairs ranked the same way by `ρ` and by `σ`. -/
def agreeVec (ρ σ : Fin 3 → ℕ) : ℕ :=
  ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin 3 × Fin 3 => ρ p.1 < ρ p.2 ∧ σ p.1 < σ p.2).card

section Bridges

variable {V : Type*} [Fintype V] {P : Profile (Fin 3) V} {ρ : V → Fin 3 → ℕ}

/-- `supporters` as a count over rank vectors. -/
theorem supporters_eq_rank (hP : ∀ i a b, (P i).lt a b ↔ ρ i a < ρ i b) (a b : Fin 3) :
    supporters P a b = Finset.univ.filter fun i => ρ i a < ρ i b :=
  filter_univ_congr_rank fun i => hP i a b

/-- Pairwise majority as a count over rank vectors. -/
theorem majorityPrefers_iff_rank (hP : ∀ i a b, (P i).lt a b ↔ ρ i a < ρ i b) (a b : Fin 3) :
    MajorityPrefers P a b ↔ Fintype.card V < 2 * rankCount ρ a b := by
  rw [MajorityPrefers, supporters_eq_rank hP, rankCount]

/-- `netPreference` as a difference of counts over rank vectors. -/
theorem netPreference_eq_rank (hP : ∀ i a b, (P i).lt a b ↔ ρ i a < ρ i b) (a b : Fin 3) :
    netPreference P a b = (rankCount ρ a b : ℤ) - rankCount ρ b a := by
  rw [netPreference, filter_univ_congr_rank fun i => hP i a b,
    filter_univ_congr_rank fun i => hP i b a,
    rankCount, rankCount]

/-- `rankAbove` of a ballot given by a rank vector. -/
theorem rankAbove_eq_rank {r : Ranking3} {σ : Fin 3 → ℕ} (hr : ∀ a b, r.lt a b ↔ σ a < σ b)
    (a : Fin 3) : rankAbove r a = (Finset.univ.filter fun b => σ b < σ a).card := by
  rw [rankAbove, filter_univ_congr_rank fun b => hr b a]

/-- Positional scores as sums over rank vectors. -/
theorem scoringScore_eq_rank (hP : ∀ i a b, (P i).lt a b ↔ ρ i a < ρ i b) (w : ℕ → ℤ) :
    scoringScore w P = fun a => ∑ i, w (Finset.univ.filter fun b => ρ i b < ρ i a).card := by
  funext a
  exact Finset.sum_congr rfl fun i _ => by rw [rankAbove_eq_rank (hP i)]

/-- Borda scores as sums over rank vectors. -/
theorem bordaScore_eq_rank (hP : ∀ i a b, (P i).lt a b ↔ ρ i a < ρ i b) (a : Fin 3) :
    bordaScore P a = ∑ i, (Finset.univ.filter fun b => ρ i a < ρ i b).card :=
  Finset.sum_congr rfl fun i _ => by rw [filter_univ_congr_rank fun b => hP i a b]

/-- Copeland scores as counts over rank vectors, for `n` voters. -/
theorem copelandScore_eq_rank (hP : ∀ i a b, (P i).lt a b ↔ ρ i a < ρ i b) {n : ℕ}
    (hn : Fintype.card V = n) :
    copelandScore P = fun a =>
      ((Finset.univ.filter fun b => n < 2 * rankCount ρ a b).card : ℤ) -
        (Finset.univ.filter fun b => n < 2 * rankCount ρ b a).card := by
  funext a
  rw [copelandScore,
    filter_univ_congr_rank fun b => (majorityPrefers_iff_rank hP a b).trans (by rw [hn]),
    filter_univ_congr_rank fun b => (majorityPrefers_iff_rank hP b a).trans (by rw [hn])]

end Bridges

/-- `kendallTau` of two ballots given by rank vectors. -/
theorem kendallTau_eq_rank {r s : Ranking3} {ρ σ : Fin 3 → ℕ} (hr : ∀ a b, r.lt a b ↔ ρ a < ρ b)
    (hs : ∀ a b, s.lt a b ↔ σ a < σ b) : kendallTau r s = kdVec ρ σ := by
  rw [kendallTau, kdVec]
  congr 1
  ext p
  simp only [Finset.mem_filter, hr, hs]

/-- The library profile votes by the rank vectors `crank i`. -/
theorem condorcetProfile_lt_crank (i a b : Fin 3) :
    (condorcetProfile i).lt a b ↔ crank i a < crank i b :=
  Iff.rfl

/-! ## Six labeled rankings -/

/-- The six strict rankings of `A = 0`, `B = 1`, `C = 2`, named by their ballot words. -/
inductive Label
  | ABC
  | ACB
  | BAC
  | BCA
  | CAB
  | CBA
  deriving DecidableEq, Repr

namespace Label

instance : Fintype Label where
  elems := ⟨↑[ABC, ACB, BAC, BCA, CAB, CBA], by decide⟩
  complete l := by cases l <;> decide

/-- The alternative in each position, top first. -/
def word : Label → Fin 3 → Fin 3
  | ABC => ![0, 1, 2]
  | ACB => ![0, 2, 1]
  | BAC => ![1, 0, 2]
  | BCA => ![1, 2, 0]
  | CAB => ![2, 0, 1]
  | CBA => ![2, 1, 0]

/-- The position of each alternative (`0` is the top), written independently of `word`. -/
def rank : Label → Fin 3 → ℕ
  | ABC => ![0, 1, 2]
  | ACB => ![0, 2, 1]
  | BAC => ![1, 0, 2]
  | BCA => ![2, 0, 1]
  | CAB => ![1, 2, 0]
  | CBA => ![2, 1, 0]

/-- The hand-written ranks and words are inverse fixtures. -/
theorem rank_word : ∀ (l : Label) (k : Fin 3), l.rank (l.word k) = k := by decide

theorem rank_injective (l : Label) : Function.Injective l.rank := by
  have h : ∀ (l : Label) (a b : Fin 3), l.rank a = l.rank b → a = b := by decide
  exact fun a b => h l a b

/-- The strict ranking named by a label. -/
def order (l : Label) : Ranking3 :=
  rankOrder l.rank l.rank_injective

theorem order_lt (l : Label) (a b : Fin 3) : l.order.lt a b ↔ l.rank a < l.rank b :=
  Iff.rfl

/-- The top alternative of a labeled ranking. -/
def top (l : Label) : Fin 3 :=
  l.word 0

theorem top_lt (l : Label) (b : Fin 3) (hb : b ≠ l.top) : l.order.lt l.top b := by
  have h : ∀ (l : Label) (b : Fin 3), b ≠ l.top → l.rank l.top < l.rank b := by decide
  exact h l b hb

end Label

/-- Two ballots given by rank vectors are equal when the vectors order every pair alike. -/
theorem ranking_eq_of_rank_iff {r s : Ranking3} {ρ σ : Fin 3 → ℕ} (hr : ∀ a b, r.lt a b ↔ ρ a < ρ b)
    (hs : ∀ a b, s.lt a b ↔ σ a < σ b) (h : ∀ a b, ρ a < ρ b ↔ σ a < σ b) : r = s :=
  MathlibExt.Order.StrictTotalOrder.ext <| funext fun a => funext fun b =>
    propext <| (hr a b).trans <| (h a b).trans (hs a b).symm

/-- The library profile is `ABC`, `BCA`, `CAB`, checked against the hand-written fixtures. -/
theorem condorcetProfile_eq_labels :
    condorcetProfile 0 = Label.ABC.order ∧ condorcetProfile 1 = Label.BCA.order ∧
      condorcetProfile 2 = Label.CAB.order :=
  ⟨ranking_eq_of_rank_iff (condorcetProfile_lt_crank 0) (Label.order_lt _) (by decide),
    ranking_eq_of_rank_iff (condorcetProfile_lt_crank 1) (Label.order_lt _) (by decide),
    ranking_eq_of_rank_iff (condorcetProfile_lt_crank 2) (Label.order_lt _) (by decide)⟩

/-- A ranking containing every pair that a labeled ranking orders is that ranking. -/
theorem eq_order_of_lt (r : Ranking3) (l : Label)
    (h : ∀ a b, l.rank a < l.rank b → r.lt a b) : r = l.order := by
  refine MathlibExt.Order.StrictTotalOrder.ext <| funext fun a => funext fun b => propext ?_
  rw [Label.order_lt]
  refine ⟨fun hab => ?_, h a b⟩
  by_contra hn
  rcases eq_or_ne a b with rfl | hne
  · exact r.irrefl a hab
  · have hba : l.rank b < l.rank a :=
      lt_of_le_of_ne (not_lt.mp hn) fun e => hne (l.rank_injective e.symm)
    exact r.irrefl a (r.trans hab (h b a hba))

/-- **Exhaustion.** Every strict ranking of `Fin 3` is one of the six labeled rankings. -/
theorem exists_label (r : Ranking3) : ∃ l : Label, r = l.order := by
  rcases r.total (by decide : (0 : Fin 3) ≠ 1) with h01 | h01 <;>
  rcases r.total (by decide : (0 : Fin 3) ≠ 2) with h02 | h02 <;>
  rcases r.total (by decide : (1 : Fin 3) ≠ 2) with h12 | h12
  · exact ⟨.ABC, eq_order_of_lt r _ (by
      intro a b h; fin_cases a <;> fin_cases b <;> first | exact absurd h (by decide) | assumption)⟩
  · exact ⟨.ACB, eq_order_of_lt r _ (by
      intro a b h; fin_cases a <;> fin_cases b <;> first | exact absurd h (by decide) | assumption)⟩
  · exact (r.irrefl 0 (r.trans (r.trans h01 h12) h02)).elim
  · exact ⟨.CAB, eq_order_of_lt r _ (by
      intro a b h; fin_cases a <;> fin_cases b <;> first | exact absurd h (by decide) | assumption)⟩
  · exact ⟨.BAC, eq_order_of_lt r _ (by
      intro a b h; fin_cases a <;> fin_cases b <;> first | exact absurd h (by decide) | assumption)⟩
  · exact (r.irrefl 1 (r.trans (r.trans h01 h02) h12)).elim
  · exact ⟨.BCA, eq_order_of_lt r _ (by
      intro a b h; fin_cases a <;> fin_cases b <;> first | exact absurd h (by decide) | assumption)⟩
  · exact ⟨.CBA, eq_order_of_lt r _ (by
      intro a b h; fin_cases a <;> fin_cases b <;> first | exact absurd h (by decide) | assumption)⟩

/-- The six labeled rankings are pairwise distinct. -/
theorem order_injective : Function.Injective Label.order := by
  have h : ∀ l m : Label, (∀ a b : Fin 3, l.rank a < l.rank b ↔ m.rank a < m.rank b) → l = m := by
    decide
  intro l m hlm
  exact h l m fun a b => by
    rw [← Label.order_lt, ← Label.order_lt, hlm]

/-- There are exactly six strict rankings of three alternatives. -/
theorem card_ranking3 : Nat.card Ranking3 = 6 := by
  have e : Label ≃ Ranking3 := Equiv.ofBijective Label.order
    ⟨order_injective, fun r => (exists_label r).imp fun _ h => h.symm⟩
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card]
  rfl

/-! ## Week 2: pairwise tallies and margins -/

/-- Counts of voters ranking `a` above `b` in the cycle, one per ordered pair. -/
theorem cycle_counts :
    (supporters condorcetProfile 0 1).card = 2 ∧ (supporters condorcetProfile 1 0).card = 1 ∧
      (supporters condorcetProfile 1 2).card = 2 ∧ (supporters condorcetProfile 2 1).card = 1 ∧
      (supporters condorcetProfile 2 0).card = 2 ∧ (supporters condorcetProfile 0 2).card = 1 := by
  simp only [supporters_eq_rank condorcetProfile_lt_crank]
  decide

/-- The reverse count that the library states nowhere: one voter ranks `C` above `B`. -/
theorem cycle_supporters_21 : supporters condorcetProfile 2 1 = {2} := by
  rw [supporters_eq_rank condorcetProfile_lt_crank]
  decide

/-- The new count agrees with the counts the library proves. -/
example : (supporters condorcetProfile 2 1).card = 1 ∧
    (supporters condorcetProfile 0 1).card = 2 ∧ (supporters condorcetProfile 1 0).card = 1 :=
  ⟨cycle_counts.2.2.2.1, condorcet_card01, condorcet_card10⟩

/-- Every pair of distinct alternatives splits the three voters two against one. -/
theorem cycle_counts_two_one :
    ∀ a b : Fin 3, a ≠ b →
      ((supporters condorcetProfile a b).card = 2 ∧ (supporters condorcetProfile b a).card = 1) ∨
        ((supporters condorcetProfile a b).card = 1 ∧
          (supporters condorcetProfile b a).card = 2) := by
  simp only [supporters_eq_rank condorcetProfile_lt_crank]
  decide

/-- Margins on the cycle: `+1` along `A → B → C → A`, `-1` against it. -/
theorem cycle_margins :
    netPreference condorcetProfile 0 1 = 1 ∧ netPreference condorcetProfile 1 2 = 1 ∧
      netPreference condorcetProfile 2 0 = 1 ∧ netPreference condorcetProfile 1 0 = -1 ∧
      netPreference condorcetProfile 2 1 = -1 ∧ netPreference condorcetProfile 0 2 = -1 := by
  simp only [netPreference_eq_rank condorcetProfile_lt_crank]
  decide

/-- The reverse margins also follow from the library's antisymmetry lemma. -/
example : netPreference condorcetProfile 2 1 = -1 := by
  rw [netPreference_antisymm, cycle_margins.2.1]

/-- The library's majority cycle, read off the margins. -/
example : IsMajorityCycle condorcetProfile 0 1 2 := by
  simp only [IsMajorityCycle, majorityPrefers_iff_netPreference_pos, cycle_margins.1,
    cycle_margins.2.1, cycle_margins.2.2.1]
  decide

/-- `C` does not beat `B`. -/
example : ¬ MajorityPrefers condorcetProfile 2 1 := by
  rw [majorityPrefers_iff_netPreference_pos, cycle_margins.2.2.2.2.1]
  decide

/-- Rank vectors of the even split: one voter `ABC`, one voter `CBA`. -/
def splitRank (i : Fin 2) : Fin 3 → ℕ :=
  if i = 0 then Label.ABC.rank else Label.CBA.rank

theorem splitRank_injective (i : Fin 2) : Function.Injective (splitRank i) := by
  have h : ∀ (i : Fin 2) (a b : Fin 3), splitRank i a = splitRank i b → a = b := by decide
  exact fun a b => h i a b

/-- Two voters with opposite ballots. -/
def splitProfile : Profile (Fin 3) (Fin 2) :=
  ofRanks splitRank splitRank_injective

theorem splitProfile_lt (i : Fin 2) (a b : Fin 3) :
    (splitProfile i).lt a b ↔ splitRank i a < splitRank i b :=
  Iff.rfl

/-- Even split: every margin is zero and no alternative beats another by majority. -/
theorem split_zero_margin :
    ∀ a b : Fin 3, netPreference splitProfile a b = 0 ∧ ¬ MajorityPrefers splitProfile a b := by
  intro a b
  rw [majorityPrefers_iff_netPreference_pos, netPreference_eq_rank splitProfile_lt]
  revert a b
  decide

/-! ## Week 3: plurality, Borda, Copeland and tie-breaking -/

/-- The plurality score vector of `ElectionControl.pluralityRule`. -/
def pluralityVec : ℕ → ℤ := fun r => if r = 0 then 1 else 0

/-- `pluralityRule` is the winner set of positional scoring with `pluralityVec`. -/
example {Voter : Type} (C : Finset (Fin 3)) (V : Finset Voter)
    (P : Profile {a // a ∈ C} {i // i ∈ V}) :
    pluralityRule C V P = winners (scoringScore pluralityVec P) :=
  rfl

/-- Plurality scores on the cycle: one first place each. -/
theorem cycle_plurality : scoringScore pluralityVec condorcetProfile = fun _ => 1 := by
  rw [scoringScore_eq_rank condorcetProfile_lt_crank]
  funext a
  revert a
  decide

/-- Borda scores on the cycle: three each. -/
theorem cycle_borda : ∀ a, bordaScore condorcetProfile a = 3 := by
  simp only [bordaScore_eq_rank condorcetProfile_lt_crank]
  decide

/-- The library's Borda scoring vector gives the same scores. -/
example : ∀ a, scoringScore (fun k => (Fintype.card (Fin 3) : ℤ) - 1 - k) condorcetProfile a = 3 :=
  fun a => by rw [scoringScore_bordaVector, cycle_borda]; rfl

/-- Copeland scores on the cycle: one win and one loss each. -/
theorem cycle_copeland : copelandScore condorcetProfile = fun _ => 0 := by
  rw [copelandScore_eq_rank condorcetProfile_lt_crank (Fintype.card_fin 3)]
  funext a
  revert a
  decide

/-- A constant score ties every alternative. -/
theorem winners_const_fin3 (c : ℤ) : winners (fun _ : Fin 3 => c) = Finset.univ := by
  ext a
  simp [winners]

/-- **Three-way tie.** Plurality, Borda and Copeland all elect every alternative on the
cycle. -/
theorem cycle_winners :
    winners (scoringScore pluralityVec condorcetProfile) = Finset.univ ∧
      winners (fun a => (bordaScore condorcetProfile a : ℤ)) = Finset.univ ∧
      winners (copelandScore condorcetProfile) = Finset.univ := by
  refine ⟨by rw [cycle_plurality, winners_const_fin3], ?_,
    by rw [cycle_copeland, winners_const_fin3]⟩
  have : (fun a => (bordaScore condorcetProfile a : ℤ)) = fun _ => 3 :=
    funext fun a => by rw [cycle_borda]; rfl
  rw [this, winners_const_fin3]

/-- Fixed tie-break: keep the winners of least priority value. -/
def tieBreak (π : Fin 3 → ℕ) (S : Finset (Fin 3)) : Finset (Fin 3) :=
  S.filter fun a => ∀ b ∈ S, π a ≤ π b

/-- Priority `A`, then `B`, then `C`. -/
def stdPrio : Fin 3 → ℕ := fun a => a.val

/-- The reversed priority `C`, then `B`, then `A`. -/
def revPrio : Fin 3 → ℕ := fun a => 2 - a.val

/-- The tie-break selects `A` under the standard priority and `C` under the reversed one. -/
theorem cycle_tieBreak :
    tieBreak stdPrio (winners (scoringScore pluralityVec condorcetProfile)) = {0} ∧
      tieBreak revPrio (winners (scoringScore pluralityVec condorcetProfile)) = {2} := by
  rw [cycle_winners.1]
  decide

/-- Both priorities are injective. -/
theorem stdPrio_injective : Function.Injective stdPrio := by
  have h : ∀ a b : Fin 3, stdPrio a = stdPrio b → a = b := by decide
  exact fun a b => h a b

theorem revPrio_injective : Function.Injective revPrio := by
  have h : ∀ a b : Fin 3, revPrio a = revPrio b → a = b := by decide
  exact fun a b => h a b

/-- On three alternatives, an injective priority breaks the full tie to one alternative:
the result is neither empty nor everything. -/
theorem tieBreak_univ_ne {π : Fin 3 → ℕ} (hπ : Function.Injective π) :
    tieBreak π Finset.univ ≠ ∅ ∧ tieBreak π Finset.univ ≠ Finset.univ := by
  constructor
  · intro h
    obtain ⟨a, -, ha⟩ := Finset.exists_min_image Finset.univ π Finset.univ_nonempty
    have hmem : a ∈ tieBreak π Finset.univ := by
      simp only [tieBreak, Finset.mem_filter, Finset.mem_univ, true_and]
      exact fun b _ => ha b (Finset.mem_univ b)
    rw [h] at hmem
    exact Finset.notMem_empty a hmem
  · intro h
    have h0 : (0 : Fin 3) ∈ tieBreak π Finset.univ := by rw [h]; exact Finset.mem_univ 0
    have h1 : (1 : Fin 3) ∈ tieBreak π Finset.univ := by rw [h]; exact Finset.mem_univ 1
    simp only [tieBreak, Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
    exact absurd (hπ (le_antisymm (h0 1 trivial) (h1 0 trivial)))
      (by decide)

/-- Rotation of the cycle: relabeling the alternatives by `a ↦ a + 1` while moving every ballot
to the next voter leaves the profile unchanged. The symmetry moves voters too, so only a rule
that is both anonymous and neutral must respect it. -/
theorem cycle_rotation_invariant :
    ∀ i a b : Fin 3, (condorcetProfile (i + 1)).lt (a + 1) (b + 1) ↔
      (condorcetProfile i).lt a b := by
  simp only [condorcetProfile_lt_crank]
  decide

/-- The rotation `A ↦ B ↦ C ↦ A`, used on alternatives and on voters. -/
def rot : Equiv.Perm (Fin 3) where
  toFun a := a + 1
  invFun a := a - 1
  left_inv a := by fin_cases a <;> rfl
  right_inv a := by fin_cases a <;> rfl

/-- Relabel the alternatives of a ballot by `σ`: `σ a` is ranked above `σ b` exactly when `a`
was ranked above `b`. -/
def relabel (σ : Equiv.Perm (Fin 3)) (r : Ranking3) : Ranking3 where
  lt x y := r.lt (σ.symm x) (σ.symm y)
  irrefl _ := r.irrefl _
  trans h₁ h₂ := r.trans h₁ h₂
  total h := r.total fun e => h (σ.symm.injective e)

/-- A set-valued rule for three voters and three alternatives is anonymous: permuting the
voters leaves its output unchanged. -/
def Anonymous3 (F : Profile (Fin 3) (Fin 3) → Finset (Fin 3)) : Prop :=
  ∀ (τ : Equiv.Perm (Fin 3)) (P : Profile (Fin 3) (Fin 3)), F (fun i => P (τ i)) = F P

/-- A set-valued rule for three voters and three alternatives is neutral: relabeling the
alternatives relabels its output. -/
def Neutral3 (F : Profile (Fin 3) (Fin 3) → Finset (Fin 3)) : Prop :=
  ∀ (σ : Equiv.Perm (Fin 3)) (P : Profile (Fin 3) (Fin 3)),
    F (fun i => relabel σ (P i)) = (F P).map σ.toEmbedding

/-- Relabeling the alternatives of the cycle by `rot` gives the cycle with its voters
rotated by `rot`. -/
theorem relabel_rot_condorcetProfile :
    (fun i => relabel rot (condorcetProfile i)) = fun i => condorcetProfile (rot i) := by
  funext i
  refine ranking_eq_of_rank_iff (ρ := fun a => crank i (a - 1)) (σ := crank (i + 1))
    (fun _ _ => Iff.rfl) (condorcetProfile_lt_crank (i + 1)) ?_
  revert i
  decide

/-- **Anonymity and neutrality on the cycle.** On the original cycle, a rule that is both
anonymous and neutral returns a set fixed by the rotation of the alternatives: no
alternative or all three. Neither property alone forces this, because the symmetry moves
the voters as well as the alternatives. -/
theorem anonymous_neutral_cycle (F : Profile (Fin 3) (Fin 3) → Finset (Fin 3))
    (hA : Anonymous3 F) (hN : Neutral3 F) :
    F condorcetProfile = ∅ ∨ F condorcetProfile = Finset.univ := by
  have hfix : (F condorcetProfile).map rot.toEmbedding = F condorcetProfile := by
    rw [← hN rot condorcetProfile, relabel_rot_condorcetProfile, hA rot condorcetProfile]
  have key : ∀ S : Finset (Fin 3), S.map rot.toEmbedding = S → S = ∅ ∨ S = Finset.univ := by
    decide
  exact key _ hfix

/-- Set-valued winner rules pass this test on the cycle (`cycle_winners`: all three
alternatives). A fixed tie-break after Copeland does not: for every injective priority it
returns one alternative, so the composite single-winner rule is not both anonymous and
neutral. -/
theorem tieBreak_copeland_not_anonymous_neutral {π : Fin 3 → ℕ} (hπ : Function.Injective π) :
    ¬ (Anonymous3 (fun P => tieBreak π (winners (copelandScore P))) ∧
        Neutral3 (fun P => tieBreak π (winners (copelandScore P)))) := by
  rintro ⟨hA, hN⟩
  have h : tieBreak π (winners (copelandScore condorcetProfile)) = ∅ ∨
      tieBreak π (winners (copelandScore condorcetProfile)) = Finset.univ :=
    anonymous_neutral_cycle _ hA hN
  rw [cycle_winners.2.2] at h
  exact h.elim (tieBreak_univ_ne hπ).1 (tieBreak_univ_ne hπ).2

/-! ## Week 14: Kemeny rankings of the cycle -/

/-- Kemeny score of a labeled ranking, computed on rank vectors. -/
def kemenyVec (l : Label) : ℕ :=
  ∑ i : Fin 3, kdVec (crank i) l.rank

/-- The library Kemeny score of a labeled ranking is the rank-vector count. -/
theorem cycle_kemenyScore_order (l : Label) : kemenyScore condorcetProfile l.order = kemenyVec l :=
  Finset.sum_congr rfl fun i _ =>
    kendallTau_eq_rank (condorcetProfile_lt_crank i) (Label.order_lt l)

/-- Expected Kemeny scores, tabulated by hand. -/
def kemenyTable : Label → ℕ
  | .ABC => 4
  | .ACB => 5
  | .BAC => 5
  | .BCA => 4
  | .CAB => 4
  | .CBA => 5

/-- **Kemeny scores** `4, 5, 5, 4, 4, 5` for `ABC, ACB, BAC, BCA, CAB, CBA`. -/
theorem cycle_kemenyScore_eq_table (l : Label) :
    kemenyScore condorcetProfile l.order = kemenyTable l := by
  rw [cycle_kemenyScore_order]
  revert l
  decide

open Classical in
/-- Direct pairwise agreement of two rankings: the ordered pairs both rank the same way, so each
agreeing unordered pair counts once. Counted directly, not as a complement of `kendallTau`. -/
noncomputable def fixtureAgreement (r s : Ranking3) : ℕ :=
  ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin 3 × Fin 3 => r.lt p.1 p.2 ∧ s.lt p.1 p.2).card

/-- Total agreement of a ranking with the ballots of a profile. -/
noncomputable def fixtureProfileAgreement {V : Type*} [Fintype V] (P : Profile (Fin 3) V)
    (s : Ranking3) : ℕ :=
  ∑ i, fixtureAgreement (P i) s

/-- `fixtureAgreement` of two ballots given by rank vectors. -/
theorem fixtureAgreement_eq_rank {r s : Ranking3} {ρ σ : Fin 3 → ℕ}
    (hr : ∀ a b, r.lt a b ↔ ρ a < ρ b) (hs : ∀ a b, s.lt a b ↔ σ a < σ b) :
    fixtureAgreement r s = agreeVec ρ σ := by
  rw [fixtureAgreement, agreeVec]
  congr 1
  ext p
  simp only [Finset.mem_filter, hr, hs]

/-- Expected agreements, tabulated by hand. -/
def agreementTable : Label → ℕ
  | .ABC => 5
  | .ACB => 4
  | .BAC => 4
  | .BCA => 5
  | .CAB => 5
  | .CBA => 4

/-- **Agreements** `5, 4, 4, 5, 5, 4` (out of 9) for `ABC, ACB, BAC, BCA, CAB, CBA`. -/
theorem cycle_agreement_eq_table (l : Label) :
    fixtureProfileAgreement condorcetProfile l.order = agreementTable l := by
  rw [fixtureProfileAgreement, Finset.sum_congr rfl fun i _ =>
    fixtureAgreement_eq_rank (condorcetProfile_lt_crank i) (Label.order_lt l)]
  revert l
  decide

/-- For every strict ranking, agreement and Kemeny score add up to `3 * choose 3 2 = 9`:
three voters, three unordered pairs each. -/
theorem cycle_agreement_add_kemenyScore (r : Ranking3) :
    fixtureProfileAgreement condorcetProfile r + kemenyScore condorcetProfile r =
      Fintype.card (Fin 3) * Nat.choose 3 2 := by
  obtain ⟨l, rfl⟩ := exists_label r
  rw [cycle_agreement_eq_table, cycle_kemenyScore_eq_table]
  revert l
  decide

/-- Every strict ranking scores `4` (agreement `5`) or `5` (agreement `4`). -/
theorem cycle_kemenyScore_cases (r : Ranking3) :
    (kemenyScore condorcetProfile r = 4 ∧ fixtureProfileAgreement condorcetProfile r = 5 ∧
        (r = Label.ABC.order ∨ r = Label.BCA.order ∨ r = Label.CAB.order)) ∨
      (kemenyScore condorcetProfile r = 5 ∧ fixtureProfileAgreement condorcetProfile r = 4 ∧
        (r = Label.ACB.order ∨ r = Label.BAC.order ∨ r = Label.CBA.order)) := by
  obtain ⟨l, rfl⟩ := exists_label r
  simp only [cycle_kemenyScore_eq_table, cycle_agreement_eq_table, order_injective.eq_iff]
  revert l
  decide

/-- A labeled ranking is Kemeny-optimal exactly when it is `ABC`, `BCA` or `CAB`. -/
theorem cycle_isKemenyRanking_order_iff (l : Label) :
    IsKemenyRanking condorcetProfile l.order ↔ l = .ABC ∨ l = .BCA ∨ l = .CAB := by
  have hall : ∀ s : Ranking3, ∃ m : Label, s = m.order := exists_label
  constructor
  · intro h
    have := h Label.ABC.order
    clear h
    rw [cycle_kemenyScore_eq_table, cycle_kemenyScore_eq_table] at this
    revert this
    revert l
    decide
  · intro hl s
    obtain ⟨m, rfl⟩ := hall s
    rw [cycle_kemenyScore_eq_table, cycle_kemenyScore_eq_table]
    revert hl
    revert l m
    decide

/-- **All Kemeny rankings of the cycle**: exactly the three rotations `ABC`, `BCA`, `CAB`,
the ballots themselves. -/
theorem cycle_isKemenyRanking_iff (r : Ranking3) :
    IsKemenyRanking condorcetProfile r ↔
      r = Label.ABC.order ∨ r = Label.BCA.order ∨ r = Label.CAB.order := by
  obtain ⟨l, rfl⟩ := exists_label r
  simp only [cycle_isKemenyRanking_order_iff, order_injective.eq_iff]

/-- The Kemeny optima are exactly the ballots of the profile. -/
example (r : Ranking3) : IsKemenyRanking condorcetProfile r ↔ ∃ i, r = condorcetProfile i := by
  obtain ⟨h0, h1, h2⟩ := condorcetProfile_eq_labels
  rw [cycle_isKemenyRanking_iff]
  constructor
  · rintro (h | h | h)
    exacts [⟨0, h.trans h0.symm⟩, ⟨1, h.trans h1.symm⟩, ⟨2, h.trans h2.symm⟩]
  · rintro ⟨i, rfl⟩
    fin_cases i
    exacts [Or.inl h0, Or.inr (Or.inl h1), Or.inr (Or.inr h2)]

/-- Each alternative tops some Kemeny ranking, matching the three-way tie of week 3. -/
theorem cycle_kemeny_tops (a : Fin 3) :
    a ∈ winners (copelandScore condorcetProfile) ∧
      ∃ r, IsKemenyRanking condorcetProfile r ∧ ∀ b, b ≠ a → r.lt a b := by
  refine ⟨by rw [cycle_winners.2.2]; exact Finset.mem_univ a, ?_⟩
  have key : ∀ a : Fin 3, ∃ l : Label, (l = .ABC ∨ l = .BCA ∨ l = .CAB) ∧ l.top = a := by
    decide
  obtain ⟨l, hl, rfl⟩ := key a
  exact ⟨l.order, (cycle_isKemenyRanking_order_iff l).mpr hl, l.top_lt⟩

/-- Lexicographic key of a ranking's word under a priority `π` on the alternatives: the
priorities of its first, second and third alternatives, ordered by Mathlib's `Lex` order on
products. Any `π : Fin 3 → ℕ` is accepted; no bound on its values is assumed. -/
def lexKey (π : Fin 3 → ℕ) (l : Label) : Lex (ℕ × Lex (ℕ × ℕ)) :=
  toLex (π (l.word 0), toLex (π (l.word 1), π (l.word 2)))

/-- The key order is the lexicographic order of the priority-mapped words. -/
theorem lexKey_le_iff (π : Fin 3 → ℕ) (l m : Label) :
    lexKey π l ≤ lexKey π m ↔ π (l.word 0) < π (m.word 0) ∨
      (π (l.word 0) = π (m.word 0) ∧ (π (l.word 1) < π (m.word 1) ∨
        (π (l.word 1) = π (m.word 1) ∧ π (l.word 2) ≤ π (m.word 2)))) := by
  simp only [lexKey, Prod.Lex.toLex_le_toLex]

/-- The standard order lists the labels as `ABC < ACB < BAC < BCA < CAB < CBA`. -/
theorem lexKey_std_chain :
    lexKey stdPrio .ABC < lexKey stdPrio .ACB ∧ lexKey stdPrio .ACB < lexKey stdPrio .BAC ∧
      lexKey stdPrio .BAC < lexKey stdPrio .BCA ∧ lexKey stdPrio .BCA < lexKey stdPrio .CAB ∧
      lexKey stdPrio .CAB < lexKey stdPrio .CBA := by
  decide

/-- Among the Kemeny-optimal labels, those of least key. -/
def kemenySelect (π : Fin 3 → ℕ) : Finset Label :=
  (Finset.univ.filter fun l : Label => ∀ m, kemenyVec l ≤ kemenyVec m).filter fun l =>
    ∀ m ∈ Finset.univ.filter (fun l : Label => ∀ m, kemenyVec l ≤ kemenyVec m),
      lexKey π l ≤ lexKey π m

/-- **Lexicographic tie-break.** The least optimal ranking is `ABC` with top `A`; the reversed
priority selects `CAB` with top `C`. -/
theorem kemenySelect_eq :
    kemenySelect stdPrio = {.ABC} ∧ kemenySelect revPrio = {.CAB} ∧
      Label.ABC.top = 0 ∧ Label.CAB.top = 2 := by
  decide

/-- The selection is the lexicographically least `IsKemenyRanking` of the library. -/
theorem kemenySelect_spec :
    IsKemenyRanking condorcetProfile Label.ABC.order ∧
      (∀ l : Label, IsKemenyRanking condorcetProfile l.order →
        lexKey stdPrio .ABC ≤ lexKey stdPrio l) ∧
      IsKemenyRanking condorcetProfile Label.CAB.order ∧
      ∀ l : Label, IsKemenyRanking condorcetProfile l.order →
        lexKey revPrio .CAB ≤ lexKey revPrio l := by
  simp only [cycle_isKemenyRanking_order_iff]
  decide

/-- Regression: the injective priority `A = 0`, `B = 4`, `C = 1` overflows a base-3 code
`9 x + 3 y + z`, under which `ABC` and `CAB` would both get `13` and tie. The lexicographic
key separates them and the selection is `ABC` alone. -/
example : (9 * 0 + 3 * 4 + 1 : ℕ) = 9 * 1 + 3 * 0 + 4 ∧
    lexKey ![0, 4, 1] .ABC < lexKey ![0, 4, 1] .CAB ∧ kemenySelect ![0, 4, 1] = {.ABC} := by
  decide

/-- Regression with large priority values: `A = 10`, `B = 3`, `C = 7` select `BCA`. -/
example : kemenySelect ![10, 3, 7] = {.BCA} := by
  decide

/-- Kemeny optimality of a labeled ranking, on rank vectors. -/
theorem isKemenyRanking_order_iff_vec (l : Label) :
    IsKemenyRanking condorcetProfile l.order ↔ ∀ m, kemenyVec l ≤ kemenyVec m := by
  constructor
  · intro h m
    have := h m.order
    rwa [cycle_kemenyScore_order, cycle_kemenyScore_order] at this
  · intro h s
    obtain ⟨m, rfl⟩ := exists_label s
    rw [cycle_kemenyScore_order, cycle_kemenyScore_order]
    exact h m

/-- Membership in the selection, for every priority. -/
theorem mem_kemenySelect_iff (π : Fin 3 → ℕ) (l : Label) :
    l ∈ kemenySelect π ↔ IsKemenyRanking condorcetProfile l.order ∧
      ∀ m : Label, IsKemenyRanking condorcetProfile m.order → lexKey π l ≤ lexKey π m := by
  simp only [kemenySelect, Finset.mem_filter, Finset.mem_univ, true_and,
    isKemenyRanking_order_iff_vec]

/-- The three optima have distinct tops, one for each alternative. -/
theorem optimum_top :
    (∀ l m : Label, IsKemenyRanking condorcetProfile l.order →
        IsKemenyRanking condorcetProfile m.order → l.top = m.top → l = m) ∧
      ∀ a : Fin 3, ∃ l : Label, IsKemenyRanking condorcetProfile l.order ∧ l.top = a := by
  simp only [cycle_isKemenyRanking_order_iff]
  decide

/-- For an injective priority, two optima compare by the priorities of their tops. -/
theorem lexKey_le_iff_top {π : Fin 3 → ℕ} (hπ : Function.Injective π) {l m : Label}
    (hl : IsKemenyRanking condorcetProfile l.order)
    (hm : IsKemenyRanking condorcetProfile m.order) :
    lexKey π l ≤ lexKey π m ↔ π l.top ≤ π m.top := by
  by_cases hlm : l = m
  · subst hlm
    exact iff_of_true le_rfl le_rfl
  · have hne : π l.top ≠ π m.top := fun h => hlm (optimum_top.1 l m hl hm (hπ h))
    rw [lexKey_le_iff]
    change π l.top < π m.top ∨ (π l.top = π m.top ∧ _) ↔ π l.top ≤ π m.top
    exact ⟨fun h => h.elim le_of_lt fun h' => absurd h'.1 hne,
      fun h => Or.inl (lt_of_le_of_ne h hne)⟩

/-- **Lexicographic tie-break for every injective priority.** A label is selected exactly when
it is a Kemeny ranking whose top has the least priority. -/
theorem mem_kemenySelect_iff_top {π : Fin 3 → ℕ} (hπ : Function.Injective π) (l : Label) :
    l ∈ kemenySelect π ↔ IsKemenyRanking condorcetProfile l.order ∧ ∀ a, π l.top ≤ π a := by
  rw [mem_kemenySelect_iff]
  refine and_congr_right fun hl => ⟨fun h a => ?_, fun h m hm => ?_⟩
  · obtain ⟨m, hm, rfl⟩ := optimum_top.2 a
    exact (lexKey_le_iff_top hπ hl hm).mp (h m hm)
  · exact (lexKey_le_iff_top hπ hl hm).mpr (h m.top)

/-- For every injective priority the selection is a single Kemeny ranking. -/
theorem kemenySelect_singleton {π : Fin 3 → ℕ} (hπ : Function.Injective π) :
    ∃ l, kemenySelect π = {l} := by
  obtain ⟨a, -, ha⟩ := Finset.exists_min_image Finset.univ π Finset.univ_nonempty
  obtain ⟨l, hl, rfl⟩ := optimum_top.2 a
  refine ⟨l, Finset.eq_singleton_iff_unique_mem.mpr ⟨(mem_kemenySelect_iff_top hπ l).mpr
    ⟨hl, fun b => ha b (Finset.mem_univ b)⟩, fun m hm => ?_⟩⟩
  obtain ⟨hm, hmin⟩ := (mem_kemenySelect_iff_top hπ m).mp hm
  exact optimum_top.1 m l hm hl (hπ (le_antisymm (hmin _) (ha _ (Finset.mem_univ _))))

/-- For every injective priority, the top of the Kemeny selection is the week 3 tie-break of
the Copeland winners. -/
theorem kemenySelect_top_eq_tieBreak {π : Fin 3 → ℕ} (hπ : Function.Injective π) :
    (kemenySelect π).image Label.top = tieBreak π (winners (copelandScore condorcetProfile)) := by
  rw [cycle_winners.2.2]
  ext a
  simp only [Finset.mem_image, mem_kemenySelect_iff_top hπ, tieBreak, Finset.mem_filter,
    Finset.mem_univ, true_and, forall_const]
  constructor
  · rintro ⟨l, ⟨-, h⟩, rfl⟩
    exact h
  · intro h
    obtain ⟨l, hl, rfl⟩ := optimum_top.2 a
    exact ⟨l, ⟨hl, h⟩, rfl⟩

/-- The two priorities select different optima with the same score, top `A` against top `C`,
the same tops the week 3 tie-break picks; the profile, and so every margin, is untouched. -/
theorem tieBreak_changes_selection_only :
    Label.ABC.order ≠ Label.CAB.order ∧
      kemenyScore condorcetProfile Label.ABC.order =
        kemenyScore condorcetProfile Label.CAB.order ∧
      tieBreak stdPrio (winners (copelandScore condorcetProfile)) = {Label.ABC.top} ∧
      tieBreak revPrio (winners (copelandScore condorcetProfile)) = {Label.CAB.top} ∧
      netPreference condorcetProfile 0 1 = 1 ∧ netPreference condorcetProfile 1 2 = 1 ∧
      netPreference condorcetProfile 2 0 = 1 := by
  refine ⟨fun h => absurd (order_injective h) (by decide), by
    rw [cycle_kemenyScore_eq_table, cycle_kemenyScore_eq_table]; rfl, ?_, ?_, cycle_margins.1,
    cycle_margins.2.1, cycle_margins.2.2.1⟩ <;>
  · rw [cycle_winners.2.2]; decide

/-- **One cycle, not Arrow.** On this profile pairwise majority is intransitive, so it is not
a strict ranking: majority is not a social welfare function on the unrestricted domain. This
says nothing about other rules; Arrow's theorem is the universal statement that every Pareto
and IIA social welfare function on the unrestricted strict-ranking domain, with at least three
alternatives and a finite nonempty electorate, is dictatorial. -/
theorem cycle_majority_not_ranking :
    ¬ ∃ r : Ranking3, ∀ a b, r.lt a b ↔ MajorityPrefers condorcetProfile a b := by
  rintro ⟨r, hr⟩
  exact condorcet_nmaj02 ((hr 0 2).mp
    (r.trans ((hr 0 1).mpr condorcet_maj01) ((hr 1 2).mpr condorcet_maj12)))

end

end MathlibExtTest.GameTheory.SocialChoice.CyclicRankAggregation
