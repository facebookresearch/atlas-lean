/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExtTest.GameTheory.SocialChoice.CyclicRankAggregation
public import MathlibExtTest.GameTheory.SocialChoice.CourseWeeksOneToFour
public import MathlibExt.GameTheory.SocialChoice.KemenyAgreement
public import MathlibExt.GameTheory.SocialChoice.MayIndependence
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-!
# Social choice course, weeks 6–8: worked exercises

Checked solutions of the exercises of weeks 6–8 of the course on social choice and rank
aggregation that are not already checked elsewhere, run against the library objects. The
alternatives are `A = 0`, `B = 1`, `C = 2`; ballots are the six labeled rankings `Label.order` of
`MathlibExtTest.GameTheory.SocialChoice.CyclicRankAggregation`, whose bridge
`kendallTau_eq_rank` turns each library Kemeny score into a count the kernel evaluates; labeled
profiles are `CourseWeeksOneToFour.ofLabels`, and the tie-break key is the capstone's
lexicographic `lexKey`. Scores are tabulated in the order `ABC, ACB, BAC, BCA, CAB, CBA`.

* Exercise 6.1: `P = ABC, ACB` scores `1, 1, 3, 5, 3, 5`, `Q = ABC, BAC` scores
  `1, 3, 1, 3, 5, 5`, and `P + Q` scores `2, 4, 4, 8, 8, 10`; the optimum sets are
  `{ABC, ACB}`, `{ABC, BAC}` and `{ABC}`, the intersection, both by the library reinforcement
  theorem `kemenyRankings_sumElim` and directly. In `P + Q`, `A` beats `B` three to one and `C`
  four to none, and tops the optimum (`ex61_kemenyRankings`, `ex61_supporters`).
* Exercise 6.2 (`ABC` against `CBA`) is
  `MathlibExtTest.GameTheory.SocialChoice.KemenyAgreement.kemenyRankings_onlyAbc_onlyCba`.
* Exercise 6.3: `s = ABC, BAC` scores `1, 3, 1, 3, 5, 5`, `t = ACB, CBA` scores
  `4, 2, 4, 4, 2, 2` and `s + t` scores `5, 5, 5, 7, 7, 7`. The tops of the optimum sets are
  `{A, B}`, `{A, C}` and `{A, B}`: the tops of `s` and `t` meet in `{A}`, yet `s + t` also
  elects `B`, while the ranking optima of `s` and `t` are disjoint (`ex63_kemenyTops`,
  `ex63_projection_not_reinforcing`).
* Exercise 7.2: the constant tie is anonymous, neutral and never lowers its outcome when votes
  rise, yet fails positive responsiveness; simple majority also has the first three properties,
  so they do not single it out (`constTie_boundary`, `majority_isNondecreasing`). With three
  voters, reversed majority turns `(0, 0, 0)` into `0` and `(1, 0, 0)` into `-1`.
* Exercise 8.2: a projection satisfies Pareto and IIA and is a dictatorship
  (`proj_isPareto`, `proj_isIIA`, `proj_isDictator`). With two alternatives and three voters,
  majority returns a strict ranking, satisfies Pareto and IIA, and has no dictator, so Arrow's
  theorem needs three alternatives (`binMajority_isPareto`, `binMajority_isIIA`,
  `binMajority_not_isDictatorial`, `arrow_fails_two_alternatives`).
* Exercise 8.3: Kemeny with the alphabetical tie-break (`kemenyLex`) returns `ABC` on the
  cycle and `BCA` on `ABC, BCA, BCA` (scores `4, 7, 3, 2, 6, 5`), although every voter compares
  `A` and `C` alike in the two profiles, so it violates IIA (`kemenyLex_not_isIIA`). It is
  Pareto and nondictatorial (`kemenyLex_isPareto`, `kemenyLex_not_isDictatorial`), which is how
  Arrow's theorem forces the failure (`kemenyLex_not_isIIA_of_arrow`).
-/

set_option autoImplicit false

namespace MathlibExtTest.GameTheory.SocialChoice.CourseWeeksSixToEight

open MathlibExt.Order
open MathlibExt.GameTheory.SocialChoice
open MathlibExt.GameTheory.SocialChoice.ArrowWanted
open MathlibExt.GameTheory.SocialChoice.CondorcetCycle
open MathlibExt.GameTheory.Matching.StableMechanism (rankOrder)
open MathlibExtTest.GameTheory.SocialChoice.CyclicRankAggregation
open MathlibExtTest.GameTheory.SocialChoice.CourseWeeksOneToFour (ofLabels ofLabels_lt)

@[expose] public section

/-- Strict rankings of the three alternatives `A = 0`, `B = 1`, `C = 2`. -/
local notation "Ranking3" => MathlibExt.Order.StrictTotalOrder (Fin 3)

/-- Kemeny scores of labeled rankings on a labeled profile, as rank-vector counts. -/
theorem kemenyScore_ofLabels {V : Type*} [Fintype V] (b : V → Label) (l : Label) :
    kemenyScore (ofLabels b) l.order = ∑ i, kdVec (b i).rank l.rank :=
  Finset.sum_congr rfl fun i _ => kendallTau_eq_rank (ofLabels_lt b i) (Label.order_lt l)

/-- Joining two labeled electorates gives the labeled profile of the joined ballots. -/
theorem sumElim_ofLabels {V W : Type*} (b : V → Label) (c : W → Label) :
    Sum.elim (ofLabels b) (ofLabels c) = ofLabels (Sum.elim b c) := by
  funext i
  cases i <;> rfl

/-- A labeled ranking is a Kemeny ranking exactly when its tabulated score is least. -/
theorem order_mem_kemenyRankings_iff {V : Type*} [Fintype V] (P : Profile (Fin 3) V)
    (T : Label → ℕ) (hT : ∀ l, kemenyScore P l.order = T l) (l : Label) :
    l.order ∈ kemenyRankings P ↔ ∀ m, T l ≤ T m := by
  change IsKemenyRanking P l.order ↔ _
  constructor
  · intro h m
    rw [← hT, ← hT]
    exact h m.order
  · intro h s
    obtain ⟨m, rfl⟩ := exists_label s
    rw [hT, hT]
    exact h m

/-- The Kemeny rankings of a profile are the labeled rankings of least tabulated score. -/
theorem kemenyRankings_eq_of_table {V : Type*} [Fintype V] (P : Profile (Fin 3) V)
    (T : Label → ℕ) (hT : ∀ l, kemenyScore P l.order = T l) (S : Set Label)
    (hS : ∀ l, l ∈ S ↔ ∀ m, T l ≤ T m) : kemenyRankings P = Label.order '' S := by
  ext r
  obtain ⟨l, rfl⟩ := exists_label r
  rw [order_mem_kemenyRankings_iff P T hT, Set.mem_image]
  constructor
  · intro h
    exact ⟨l, (hS l).mpr h, rfl⟩
  · rintro ⟨m, hm, e⟩
    rw [← order_injective e]
    exact (hS m).mp hm

/-! ## Exercise 6.1 -/

/-- `P = ABC, ACB`. -/
def p61 : Fin 2 → Label := ![.ABC, .ACB]

/-- `Q = ABC, BAC`. -/
def q61 : Fin 2 → Label := ![.ABC, .BAC]

/-- Tabulated Kemeny scores of `P`. -/
def tableP61 : Label → ℕ
  | .ABC => 1 | .ACB => 1 | .BAC => 3 | .BCA => 5 | .CAB => 3 | .CBA => 5

/-- Tabulated Kemeny scores of `Q`. -/
def tableQ61 : Label → ℕ
  | .ABC => 1 | .ACB => 3 | .BAC => 1 | .BCA => 3 | .CAB => 5 | .CBA => 5

/-- Tabulated Kemeny scores of `P + Q`. -/
def tablePQ61 : Label → ℕ
  | .ABC => 2 | .ACB => 4 | .BAC => 4 | .BCA => 8 | .CAB => 8 | .CBA => 10

theorem ex61_scores (l : Label) :
    kemenyScore (ofLabels p61) l.order = tableP61 l ∧
      kemenyScore (ofLabels q61) l.order = tableQ61 l ∧
      kemenyScore (Sum.elim (ofLabels p61) (ofLabels q61)) l.order = tablePQ61 l := by
  rw [kemenyScore_sumElim, kemenyScore_ofLabels, kemenyScore_ofLabels]
  revert l
  decide

/-- **Exercise 6.1.** The optimum sets of `P`, `Q` and `P + Q`; the last is the intersection,
by the reinforcement theorem and by the direct table. -/
theorem ex61_kemenyRankings :
    kemenyRankings (ofLabels p61) = {Label.ABC.order, Label.ACB.order} ∧
      kemenyRankings (ofLabels q61) = {Label.ABC.order, Label.BAC.order} ∧
      kemenyRankings (Sum.elim (ofLabels p61) (ofLabels q61)) = {Label.ABC.order} ∧
      kemenyRankings (Sum.elim (ofLabels p61) (ofLabels q61)) =
        kemenyRankings (ofLabels p61) ∩ kemenyRankings (ofLabels q61) := by
  have hP : kemenyRankings (ofLabels p61) = {Label.ABC.order, Label.ACB.order} := by
    rw [kemenyRankings_eq_of_table _ tableP61 (fun l => (ex61_scores l).1) {.ABC, .ACB}
      (by decide), Set.image_pair]
  have hQ : kemenyRankings (ofLabels q61) = {Label.ABC.order, Label.BAC.order} := by
    rw [kemenyRankings_eq_of_table _ tableQ61 (fun l => (ex61_scores l).2.1) {.ABC, .BAC}
      (by decide), Set.image_pair]
  have hPQ : kemenyRankings (Sum.elim (ofLabels p61) (ofLabels q61)) = {Label.ABC.order} := by
    rw [kemenyRankings_eq_of_table _ tablePQ61 (fun l => (ex61_scores l).2.2) {.ABC}
      (by decide), Set.image_singleton]
  have hinter : kemenyRankings (ofLabels p61) ∩ kemenyRankings (ofLabels q61) =
      {Label.ABC.order} := by
    rw [hP, hQ]
    ext r
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h | h, h' | h'⟩
      · exact h
      · exact h
      · exact absurd (order_injective (h.symm.trans h')) (by decide)
      · exact absurd (order_injective (h.symm.trans h')) (by decide)
    · intro h
      exact ⟨Or.inl h, Or.inl h⟩
  refine ⟨hP, hQ, hPQ, ?_⟩
  exact kemenyRankings_sumElim _ _ (by rw [hinter]; exact Set.singleton_nonempty _)

/-- In `P + Q` the supporter counts are `3` against `1` for `A` over `B`, and `4` against `0`
for `A` over `C`. -/
theorem ex61_supporters :
    (supporters (Sum.elim (ofLabels p61) (ofLabels q61)) 0 1).card = 3 ∧
      (supporters (Sum.elim (ofLabels p61) (ofLabels q61)) 1 0).card = 1 ∧
      (supporters (Sum.elim (ofLabels p61) (ofLabels q61)) 0 2).card = 4 ∧
      (supporters (Sum.elim (ofLabels p61) (ofLabels q61)) 2 0).card = 0 := by
  rw [sumElim_ofLabels]
  simp only [supporters_eq_rank (ofLabels_lt (Sum.elim p61 q61))]
  decide

/-- `A` is the Condorcet winner of `P + Q` and tops its optimal ranking (Kemeny–Condorcet). -/
theorem ex61_condorcet :
    IsCondorcetWinner (Sum.elim (ofLabels p61) (ofLabels q61)) 0 ∧
      ∀ b, b ≠ 0 → Label.ABC.order.lt 0 b := by
  have hcw : IsCondorcetWinner (Sum.elim (ofLabels p61) (ofLabels q61)) 0 := by
    intro b hb
    rw [sumElim_ofLabels, majorityPrefers_iff_rank (ofLabels_lt (Sum.elim p61 q61))]
    revert b
    decide
  refine ⟨hcw, fun b hb => ?_⟩
  have hmem : Label.ABC.order ∈ kemenyRankings (Sum.elim (ofLabels p61) (ofLabels q61)) := by
    rw [ex61_kemenyRankings.2.2.1]
    rfl
  exact isKemenyRanking_top_of_isCondorcetWinner _ hcw hmem b hb

/-! ## Exercise 6.3: projecting optima to their tops -/

/-- `s = ABC, BAC`. -/
def s63 : Fin 2 → Label := ![.ABC, .BAC]

/-- `t = ACB, CBA`. -/
def t63 : Fin 2 → Label := ![.ACB, .CBA]

/-- Tabulated Kemeny scores of `s`. -/
def tableS63 : Label → ℕ
  | .ABC => 1 | .ACB => 3 | .BAC => 1 | .BCA => 3 | .CAB => 5 | .CBA => 5

/-- Tabulated Kemeny scores of `t`. -/
def tableT63 : Label → ℕ
  | .ABC => 4 | .ACB => 2 | .BAC => 4 | .BCA => 4 | .CAB => 2 | .CBA => 2

/-- Tabulated Kemeny scores of `s + t`. -/
def tableST63 : Label → ℕ
  | .ABC => 5 | .ACB => 5 | .BAC => 5 | .BCA => 7 | .CAB => 7 | .CBA => 7

theorem ex63_scores (l : Label) :
    kemenyScore (ofLabels s63) l.order = tableS63 l ∧
      kemenyScore (ofLabels t63) l.order = tableT63 l ∧
      kemenyScore (Sum.elim (ofLabels s63) (ofLabels t63)) l.order = tableST63 l := by
  rw [kemenyScore_sumElim, kemenyScore_ofLabels, kemenyScore_ofLabels]
  revert l
  decide

/-- The optimum sets of `s`, `t` and `s + t`. -/
theorem ex63_kemenyRankings :
    kemenyRankings (ofLabels s63) = Label.order '' {.ABC, .BAC} ∧
      kemenyRankings (ofLabels t63) = Label.order '' {.ACB, .CAB, .CBA} ∧
      kemenyRankings (Sum.elim (ofLabels s63) (ofLabels t63)) =
        Label.order '' {.ABC, .ACB, .BAC} :=
  ⟨kemenyRankings_eq_of_table _ tableS63 (fun l => (ex63_scores l).1) _ (by decide),
    kemenyRankings_eq_of_table _ tableT63 (fun l => (ex63_scores l).2.1) _ (by decide),
    kemenyRankings_eq_of_table _ tableST63 (fun l => (ex63_scores l).2.2) _ (by decide)⟩

/-- The top alternatives of the Kemeny rankings of a profile. -/
def kemenyTops {V : Type*} [Fintype V] (P : Profile (Fin 3) V) : Set (Fin 3) :=
  {a | ∃ r ∈ kemenyRankings P, ∀ b, b ≠ a → r.lt a b}

/-- The alternative ranked above all others by a labeled ranking is its `top`. -/
theorem top_iff (l : Label) (a : Fin 3) : (∀ b, b ≠ a → l.order.lt a b) ↔ a = l.top := by
  simp only [Label.order_lt]
  revert l a
  decide

theorem kemenyTops_eq_image {V : Type*} [Fintype V] (P : Profile (Fin 3) V) (S : Set Label)
    (hP : kemenyRankings P = Label.order '' S) : kemenyTops P = Label.top '' S := by
  ext a
  simp only [kemenyTops, hP, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨l, hl, rfl⟩, h⟩
    exact ⟨l, hl, ((top_iff l a).mp h).symm⟩
  · rintro ⟨l, hl, rfl⟩
    exact ⟨l.order, ⟨l, hl, rfl⟩, (top_iff l l.top).mpr rfl⟩

/-- **Tops** `{A, B}`, `{A, C}` and `{A, B}`. -/
theorem ex63_kemenyTops :
    kemenyTops (ofLabels s63) = {0, 1} ∧ kemenyTops (ofLabels t63) = {0, 2} ∧
      kemenyTops (Sum.elim (ofLabels s63) (ofLabels t63)) = {0, 1} := by
  obtain ⟨hs, ht, hst⟩ := ex63_kemenyRankings
  rw [kemenyTops_eq_image _ _ hs, kemenyTops_eq_image _ _ ht, kemenyTops_eq_image _ _ hst]
  refine ⟨?_, ?_, ?_⟩ <;>
  · ext a
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    revert a
    decide

/-- **Projection to winners does not reinforce.** The tops of `s` and `t` meet in `{A}`, but
`s + t` elects `{A, B}`; the ranking optima of `s` and `t` are disjoint, so the reinforcement
theorem does not apply. -/
theorem ex63_projection_not_reinforcing :
    kemenyTops (ofLabels s63) ∩ kemenyTops (ofLabels t63) = {0} ∧
      kemenyTops (Sum.elim (ofLabels s63) (ofLabels t63)) ≠
        kemenyTops (ofLabels s63) ∩ kemenyTops (ofLabels t63) ∧
      kemenyRankings (ofLabels s63) ∩ kemenyRankings (ofLabels t63) = ∅ := by
  obtain ⟨hs, ht, hst⟩ := ex63_kemenyTops
  have hinter : kemenyTops (ofLabels s63) ∩ kemenyTops (ofLabels t63) = {0} := by
    rw [hs, ht]
    ext a
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    revert a
    decide
  refine ⟨hinter, ?_, ?_⟩
  · rw [hinter, hst]
    intro h
    have h1 : (1 : Fin 3) ∈ ({0} : Set (Fin 3)) := h ▸ Set.mem_insert_of_mem 0 rfl
    exact absurd h1 (by decide)
  · obtain ⟨rs, rt, -⟩ := ex63_kemenyRankings
    rw [rs, rt]
    ext r
    simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_empty_iff_false, iff_false, not_and]
    rintro ⟨l, hl, rfl⟩ ⟨m, hm, e⟩
    rcases hl with rfl | rfl <;> rcases hm with rfl | rfl | rfl <;>
      exact absurd (order_injective e) (by decide)

/-! ## Exercise 7.2: the constant tie -/

local notation "Vote" => Set.Icc (-1 : ℤ) 1

/-- The tie vote `0`. -/
def tieVote : Vote := ⟨0, by decide, by decide⟩

/-- The constant tie `D ≡ 0`. -/
def constTie {V : Type*} : (V → Vote) → Vote := fun _ => tieVote

/-- The outcome never falls when no vote falls. -/
def IsNondecreasing {V : Type*} (D : (V → Vote) → Vote) : Prop :=
  ∀ p q : V → Vote, (∀ i, (p i : ℤ) ≤ (q i : ℤ)) → (D p : ℤ) ≤ (D q : ℤ)

/-- **The constant tie.** It is anonymous, neutral and nondecreasing, yet it fails May's
Condition IV as soon as there is a voter, and so it is not simple majority. -/
theorem constTie_boundary {V : Type*} [Fintype V] [Nonempty V] :
    May.IsAnonymous (constTie (V := V)) ∧ May.IsNeutral (constTie (V := V)) ∧
      IsNondecreasing (constTie (V := V)) ∧ ¬ May.IsPositivelyResponsive (constTie (V := V)) ∧
      constTie (V := V) ≠ May.majority := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty V›
  have hnotPR : ¬ May.IsPositivelyResponsive (constTie (V := V)) := by
    intro h
    have := h (fun _ => tieVote) (Function.update (fun _ => tieVote) i₀ ⟨1, by decide, by decide⟩)
      i₀ le_rfl (fun i hi => Function.update_of_ne hi _ _) (by simp [tieVote])
    change ((tieVote : Vote) : ℤ) = 1 at this
    exact absurd this (by decide)
  refine ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ _ => le_rfl, hnotPR, ?_⟩
  intro h
  have hone := congrArg (fun D => ((D fun _ => (⟨1, by decide, by decide⟩ : Vote)) : ℤ)) h
  simp only [constTie, tieVote, May.majority, May.signVote, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one] at hone
  have hpos : (0 : ℤ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  rw [Int.sign_eq_one_of_pos hpos] at hone
  exact absurd hone (by decide)

/-- `Int.sign` is monotone. -/
theorem sign_le_sign {x y : ℤ} (h : x ≤ y) : x.sign ≤ y.sign := by
  rcases lt_trichotomy x 0 with hx | hx | hx <;> rcases lt_trichotomy y 0 with hy | hy | hy <;>
    simp only [Int.sign_eq_neg_one_of_neg, Int.sign_eq_one_of_pos, Int.sign_zero, hx, hy] <;>
    omega

/-- Simple majority is nondecreasing too: monotonicity does not separate it from the constant
tie. -/
theorem majority_isNondecreasing {V : Type*} [Fintype V] :
    IsNondecreasing (May.majority (Voter := V)) := fun _ _ h =>
  sign_le_sign (Finset.sum_le_sum fun i _ => h i)

/-- Raising the first of three voters (index `0`) leaves the constant tie at `0` and takes
reversed majority from `0` to `-1`. -/
example :
    let z : Fin 3 → Vote := fun _ => tieVote
    let r : Fin 3 → Vote := ![⟨1, by decide, by decide⟩, tieVote, tieVote]
    (constTie z : ℤ) = 0 ∧ (constTie r : ℤ) = 0 ∧ (May.reversedMajority z : ℤ) = 0 ∧
      (May.reversedMajority r : ℤ) = -1 := by
  decide +kernel

/-! ## Exercise 8.2 -/

section Projection

variable {X V : Type*}

/-- The projection to voter `d`. -/
def proj (d : V) : SocialWelfareFunction X V := fun p => p d

theorem proj_isPareto (d : V) : IsPareto (proj (X := X) d) := fun _ _ _ h => h d

theorem proj_isIIA (d : V) : IsIIA (proj (X := X) d) := fun _ _ _ _ h => h d

theorem proj_isDictator (d : V) : IsDictator (proj (X := X) d) d := fun _ _ _ h => h

/-- The projection meets every hypothesis of Arrow's theorem, and its conclusion. -/
example (d : Fin 3) (hX : ∃ a b c : Fin 3, a ≠ b ∧ a ≠ c ∧ b ≠ c) :
    IsDictatorial (proj (X := Fin 3) d) :=
  arrow_impossibility_general hX _ (proj_isPareto d) (proj_isIIA d)

end Projection

/-- `a ≻ b` on two alternatives. -/
def ord01 : MathlibExt.Order.StrictTotalOrder (Fin 2) := rankOrder ![0, 1] (by decide)

/-- `b ≻ a` on two alternatives. -/
def ord10 : MathlibExt.Order.StrictTotalOrder (Fin 2) := rankOrder ![1, 0] (by decide)

theorem ord01_lt : ord01.lt 0 1 ∧ ¬ ord01.lt 1 0 :=
  ⟨(by decide : (![0, 1] : Fin 2 → ℕ) 0 < ![0, 1] 1),
    (by decide : ¬ (![0, 1] : Fin 2 → ℕ) 1 < ![0, 1] 0)⟩

theorem ord10_lt : ord10.lt 1 0 ∧ ¬ ord10.lt 0 1 :=
  ⟨(by decide : (![1, 0] : Fin 2 → ℕ) 1 < ![1, 0] 0),
    (by decide : ¬ (![1, 0] : Fin 2 → ℕ) 0 < ![1, 0] 1)⟩

open Classical in
/-- Simple majority on two alternatives and three voters, as a social welfare function. -/
noncomputable def binMajority : SocialWelfareFunction (Fin 2) (Fin 3) :=
  fun p => if MajorityPrefers p 0 1 then ord01 else ord10

theorem binMajority_lt01 (p : Profile (Fin 2) (Fin 3)) :
    (binMajority p).lt 0 1 ↔ MajorityPrefers p 0 1 := by
  by_cases h : MajorityPrefers p 0 1
  · simp only [binMajority, h, ↓reduceIte, iff_true]
    exact ord01_lt.1
  · simp only [binMajority, h, ↓reduceIte, iff_false]
    exact ord10_lt.2

theorem lt10_iff_not_lt01 (r : MathlibExt.Order.StrictTotalOrder (Fin 2)) : r.lt 1 0 ↔ ¬ r.lt 0 1 :=
  ⟨fun h h' => r.irrefl _ (r.trans h h'),
    fun h => (r.total (by decide : (0 : Fin 2) ≠ 1)).resolve_left h⟩

theorem binMajority_lt10 (p : Profile (Fin 2) (Fin 3)) :
    (binMajority p).lt 1 0 ↔ ¬ MajorityPrefers p 0 1 :=
  (lt10_iff_not_lt01 _).trans (not_congr (binMajority_lt01 p))

/-- With three voters and two alternatives majority never ties. -/
theorem binMajority_no_tie (p : Profile (Fin 2) (Fin 3)) :
    MajorityPrefers p 0 1 ∨ MajorityPrefers p 1 0 := by
  classical
  have h10 : supporters p 1 0 = Finset.univ.filter fun i => ¬ (p i).lt 0 1 :=
    filter_univ_congr_rank fun i => lt10_iff_not_lt01 (p i)
  have h01 : supporters p 0 1 = Finset.univ.filter fun i => (p i).lt 0 1 :=
    filter_univ_congr_rank fun _ => Iff.rfl
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 3)))
    (fun i => (p i).lt 0 1)
  unfold MajorityPrefers
  rw [h01, h10]
  simp only [Finset.card_univ, Fintype.card_fin] at hsum ⊢
  omega

theorem binMajority_isPareto : IsPareto binMajority := by
  classical
  intro p a b h
  fin_cases a <;> fin_cases b
  · exact absurd (h 0) ((p 0).irrefl _)
  · change (binMajority p).lt 0 1
    rw [binMajority_lt01]
    unfold MajorityPrefers
    rw [show supporters p 0 1 = Finset.univ from
      Finset.filter_true_of_mem fun i _ => h i]
    decide
  · change (binMajority p).lt 1 0
    rw [binMajority_lt10]
    unfold MajorityPrefers
    rw [show supporters p 0 1 = ∅ from
      Finset.filter_false_of_mem fun i _ => (lt10_iff_not_lt01 (p i)).mp (h i)]
    decide
  · exact absurd (h 0) ((p 0).irrefl _)

theorem binMajority_isIIA : IsIIA binMajority := by
  classical
  intro p q a b h
  have hsupp : (∀ i, (p i).lt 0 1 ↔ (q i).lt 0 1) → supporters p 0 1 = supporters q 0 1 :=
    fun h' => Finset.filter_congr fun i _ => h' i
  fin_cases a <;> fin_cases b
  · exact iff_of_false ((binMajority p).irrefl _) ((binMajority q).irrefl _)
  · change (binMajority p).lt 0 1 ↔ (binMajority q).lt 0 1
    rw [binMajority_lt01, binMajority_lt01]
    unfold MajorityPrefers
    rw [hsupp h]
  · change (binMajority p).lt 1 0 ↔ (binMajority q).lt 1 0
    rw [binMajority_lt10, binMajority_lt10]
    unfold MajorityPrefers
    rw [hsupp fun i => not_iff_not.mp
      ((lt10_iff_not_lt01 (p i)).symm.trans ((h i).trans (lt10_iff_not_lt01 (q i))))]
  · exact iff_of_false ((binMajority p).irrefl _) ((binMajority q).irrefl _)

/-- Voter `d` alone ranks `a` above `b`. -/
def lone (d : Fin 3) : Profile (Fin 2) (Fin 3) := fun i => if i = d then ord01 else ord10

theorem lone_supporters (d : Fin 3) : supporters (lone d) 0 1 = {d} := by
  classical
  unfold supporters
  rw [filter_univ_congr_rank (q := fun i => i = d) fun i => by
    unfold lone
    split_ifs with hi
    · exact iff_of_true ord01_lt.1 hi
    · exact iff_of_false ord10_lt.2 hi]
  rw [Finset.filter_eq']
  simp

/-- Overruled two to one, voter `d` gets `b` above `a`. -/
theorem binMajority_lone (d : Fin 3) : (binMajority (lone d)).lt 1 0 := by
  rw [binMajority_lt10]
  unfold MajorityPrefers
  rw [lone_supporters, Finset.card_singleton]
  decide

/-- No voter is a dictator. -/
theorem binMajority_not_isDictatorial : ¬ IsDictatorial binMajority := by
  rintro ⟨d, hd⟩
  have hlt := hd (lone d) 0 1 (by
    change (if d = d then ord01 else ord10).lt 0 1
    simp only [↓reduceIte]
    exact ord01_lt.1)
  exact (binMajority (lone d)).irrefl _ ((binMajority (lone d)).trans hlt (binMajority_lone d))

/-- The guide's instance: at `ab, ba, ba` society ranks `b` first, against voter `0`. -/
example : (binMajority ![ord01, ord10, ord10]).lt 1 0 := by
  have h : lone 0 = ![ord01, ord10, ord10] := by
    funext i
    fin_cases i <;> rfl
  exact h ▸ binMajority_lone 0

/-- **Arrow needs three alternatives.** With two alternatives and three voters, some Pareto and
IIA social welfare function is not dictatorial. -/
theorem arrow_fails_two_alternatives :
    (¬ ∃ a b c : Fin 2, a ≠ b ∧ a ≠ c ∧ b ≠ c) ∧
      ¬ ∀ F : SocialWelfareFunction (Fin 2) (Fin 3), IsPareto F → IsIIA F → IsDictatorial F :=
  ⟨by decide, fun h =>
    binMajority_not_isDictatorial (h _ binMajority_isPareto binMajority_isIIA)⟩

/-! ## Exercise 8.3: Kemeny with the alphabetical tie-break -/

theorem lexKey_injective : Function.Injective (lexKey stdPrio) := by
  have h : ∀ l m : Label, lexKey stdPrio l = lexKey stdPrio m → l = m := by decide
  exact fun l m => h l m

theorem exists_lexLeast {V : Type*} [Fintype V] (P : Profile (Fin 3) V) :
    ∃ l : Label, IsKemenyRanking P l.order ∧
      ∀ m : Label, IsKemenyRanking P m.order → lexKey stdPrio l ≤ lexKey stdPrio m := by
  classical
  obtain ⟨r, hr⟩ := exists_isKemenyRanking P
  obtain ⟨l₀, rfl⟩ := exists_label r
  obtain ⟨l, hl, hmin⟩ := (Finset.univ.filter fun l : Label => IsKemenyRanking P l.order)
    |>.exists_min_image (lexKey stdPrio) ⟨l₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩
  exact ⟨l, (Finset.mem_filter.mp hl).2,
    fun m hm => hmin m (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)⟩

/-- The alphabetically least Kemeny ranking, as a label. -/
noncomputable def kemenyLexLabel {V : Type*} [Fintype V] (P : Profile (Fin 3) V) : Label :=
  (exists_lexLeast P).choose

/-- **Kemeny with the alphabetical tie-break**: a ranking on every profile. -/
noncomputable def kemenyLex {V : Type*} [Fintype V] : SocialWelfareFunction (Fin 3) V :=
  fun P => (kemenyLexLabel P).order

theorem kemenyLexLabel_eq {V : Type*} [Fintype V] {P : Profile (Fin 3) V} {l : Label}
    (hl : IsKemenyRanking P l.order)
    (hmin : ∀ m : Label, IsKemenyRanking P m.order → lexKey stdPrio l ≤ lexKey stdPrio m) :
    kemenyLexLabel P = l := by
  have h := (exists_lexLeast P).choose_spec
  exact lexKey_injective (le_antisymm (h.2 l hl) (hmin _ h.1))

/-- A profile with a unique optimal label returns it. -/
theorem kemenyLex_eq_of_unique {V : Type*} [Fintype V] {P : Profile (Fin 3) V} {l : Label}
    (h : ∀ m : Label, IsKemenyRanking P m.order ↔ m = l) : kemenyLex P = l.order := by
  unfold kemenyLex
  rw [kemenyLexLabel_eq ((h l).mpr rfl) fun m hm => by rw [(h m).mp hm]]

/-- On the cycle the rule returns `ABC`. -/
theorem kemenyLex_cycle : kemenyLex condorcetProfile = Label.ABC.order := by
  unfold kemenyLex
  rw [kemenyLexLabel_eq kemenySelect_spec.1 kemenySelect_spec.2.1]

/-- `ABC, BCA, BCA`. -/
def b83 : Fin 3 → Label := ![.ABC, .BCA, .BCA]

/-- Tabulated Kemeny scores of `ABC, BCA, BCA`. -/
def table83 : Label → ℕ
  | .ABC => 4 | .ACB => 7 | .BAC => 3 | .BCA => 2 | .CAB => 6 | .CBA => 5

/-- Voter `d` casts `ABC`, the other two `BCA`. -/
def loneAbc (d : Fin 3) : Fin 3 → Label := fun i => if i = d then .ABC else .BCA

theorem loneAbc_scores (d : Fin 3) (l : Label) :
    kemenyScore (ofLabels (loneAbc d)) l.order = table83 l := by
  rw [kemenyScore_ofLabels]
  revert d l
  decide

theorem b83_eq : b83 = loneAbc 0 := by
  funext i
  fin_cases i <;> rfl

/-- **`BCA` scores `2`** and every other ranking scores more, so the rule returns `BCA`. -/
theorem kemenyLex_loneAbc (d : Fin 3) : kemenyLex (ofLabels (loneAbc d)) = Label.BCA.order := by
  have key : ∀ m : Label, (∀ m', table83 m ≤ table83 m') ↔ m = .BCA := by decide
  exact kemenyLex_eq_of_unique fun m =>
    (order_mem_kemenyRankings_iff _ table83 (loneAbc_scores d) m).trans (key m)

theorem kemenyLex_b83 :
    (∀ l, kemenyScore (ofLabels b83) l.order = table83 l) ∧
      kemenyLex (ofLabels b83) = Label.BCA.order := by
  rw [b83_eq]
  exact ⟨loneAbc_scores 0, kemenyLex_loneAbc 0⟩

/-- Every voter compares `A` and `C` the same way in the two profiles. -/
theorem same_AC : ∀ i, (condorcetProfile i).lt 0 2 ↔ (ofLabels b83 i).lt 0 2 := by
  intro i
  rw [condorcetProfile_lt_crank, ofLabels_lt]
  revert i
  decide

/-- **IIA fails.** The rule ranks `A` above `C` on the cycle and `C` above `A` on
`ABC, BCA, BCA`. -/
theorem kemenyLex_not_isIIA : ¬ IsIIA (kemenyLex (V := Fin 3)) := by
  intro h
  have := h condorcetProfile (ofLabels b83) 0 2 same_AC
  rw [kemenyLex_cycle, kemenyLex_b83.2] at this
  have h1 : Label.BCA.order.lt 0 2 := this.mp ((Label.order_lt .ABC 0 2).mpr (by decide))
  exact absurd ((Label.order_lt .BCA 0 2).mp h1) (by decide)

/-- No voter is a dictator: voter `d` ranks `A` above `C`, the rule `C` above `A`. -/
theorem kemenyLex_not_isDictatorial : ¬ IsDictatorial (kemenyLex (V := Fin 3)) := by
  rintro ⟨d, hd⟩
  have h := hd (ofLabels (loneAbc d)) 0 2 (by
    rw [ofLabels_lt]
    simp only [loneAbc, ↓reduceIte]
    decide)
  rw [kemenyLex_loneAbc] at h
  exact absurd ((Label.order_lt .BCA 0 2).mp h) (by decide)

/-- If `m` ranks `b` above `a`, some ranking is strictly closer than `m` in Kendall distance
to every ballot that ranks `a` above `b`. -/
theorem exists_swap :
    ∀ (a b : Fin 3) (m : Label), m.rank b < m.rank a →
      ∃ m' : Label, ∀ l : Label, l.rank a < l.rank b →
        kdVec l.rank m'.rank < kdVec l.rank m.rank := by
  decide

/-- **Pareto.** If every voter in a nonempty finite electorate ranks `a` above `b`, the
alphabetically tie-broken Kemeny rule ranks `a` above `b` as well. -/
theorem kemenyLex_isPareto {V : Type*} [Fintype V] [Nonempty V] :
    IsPareto (kemenyLex (V := V)) := by
  classical
  intro p a b h
  obtain ⟨v⟩ := ‹Nonempty V›
  have hab : a ≠ b := fun e => (p v).irrefl a (e ▸ h v)
  set m := kemenyLexLabel p
  have hopt : IsKemenyRanking p m.order := (exists_lexLeast p).choose_spec.1
  change m.order.lt a b
  by_contra hn
  have hba : m.rank b < m.rank a := by
    rcases m.order.total hab with h' | h'
    · exact absurd h' hn
    · exact h'
  obtain ⟨m', hm'⟩ := exists_swap a b m hba
  let L : V → Label := fun i => (exists_label (p i)).choose
  have hL : ∀ i, p i = (L i).order := fun i => (exists_label (p i)).choose_spec
  have hscore : ∀ l : Label, kemenyScore p l.order = ∑ i, kdVec (L i).rank l.rank := fun l =>
    Finset.sum_congr rfl fun i _ => by
      rw [hL i]
      exact kendallTau_eq_rank (Label.order_lt _) (Label.order_lt l)
  have hlt : kemenyScore p m'.order < kemenyScore p m.order := by
    rw [hscore, hscore]
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hm' (L i) ?_
    have := h i
    rw [hL i] at this
    exact (Label.order_lt _ a b).mp this
  exact absurd (hopt m'.order) (not_le.mpr hlt)

/-- **Arrow forces the failure.** A Pareto, nondictatorial rule on three alternatives must
violate IIA. -/
theorem kemenyLex_not_isIIA_of_arrow : ¬ IsIIA (kemenyLex (V := Fin 3)) := fun hI =>
  kemenyLex_not_isDictatorial
    (arrow_impossibility_general ⟨0, 1, 2, by decide, by decide, by decide⟩ _
      kemenyLex_isPareto hI)

end

end MathlibExtTest.GameTheory.SocialChoice.CourseWeeksSixToEight
