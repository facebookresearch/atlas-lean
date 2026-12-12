/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.ResponsiveChoice
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Basic.Real.Basic

/-!
# Vertical reservations and the over-and-above choice rule

Positions are allocated through vertical categories: open positions, for which everyone is
eligible, and positions reserved for each reserve-eligible category. The over-and-above choice rule
of Sönmez and Yenmez fills the open positions with the applicants of highest merit, then each
reserve category with its remaining members of highest merit.

## Main definitions

* `overAndAboveChoiceRule`: the over-and-above choice rule, a choice rule whose open and category
  selections are top choices by merit (`IsOverAndAbove`).

## Implementation notes

* **Names.** The definitions realize the wanted definition of the same name, with the namespace and
  statement unchanged, so that the page linked to it stays linked. The docstring adds one sentence:
  the construction does not use the capacity condition.
* **Top choices.** Merit scores induce a strict total order on the individuals and an empty seat,
  with higher merit first and the empty seat last (`meritOrder`). The top `n` members of a set by
  merit are then main's `CollegeAdmissions.responsiveChoice` for this order (`topByMerit`), and they
  are a top choice in the sense of `IsTopChoice` (`isTopChoice_topByMerit`).

## References

* T. Sönmez and M. B. Yenmez, *Affirmative action in India via vertical, horizontal, and
  overlapping reservations*, Econometrica 90 (2022), 1143–1176, Section 2 (the model),
  Section 2.1 (Definition 1) and Section 2.2 (Definitions 2–4 and the over-and-above choice rule).
-/

@[expose] public section

namespace MathlibExt.GameTheory.OverAndAboveChoiceRuleWanted

open scoped BigOperators
open Finset MathlibExt.GameTheory.Matching.CollegeAdmissions

-- A choice rule: for each vertical category of positions, a single-category choice function that
-- picks eligible applicants up to the category's capacity, disjoint across categories, together
-- with its aggregate, the union of the category selections.
@[nolint docBlame]
structure ChoiceRule {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (ρ : ι → Option κ) (q : ℕ) (qRes : κ → ℕ) where
  toFun : Option κ → Finset ι → Finset ι
  mem_subset : ∀ v I, toFun v I ⊆ I
  mem_eligible : ∀ v I, toFun v I ⊆
    v.elim Finset.univ (fun c => Finset.univ.filter (fun i => ρ i = some c))
  card_le : ∀ v I, (toFun v I).card ≤ v.elim (q - ∑ c, qRes c) qRes
  pairwise_disjoint : ∀ I v v', v ≠ v' → Disjoint (toFun v I) (toFun v' I)
  aggregate : Finset ι → Finset ι
  aggregate_eq : ∀ I, aggregate I =
    toFun none I ∪ Finset.univ.biUnion (fun c => toFun (some c) I)

attribute [nolint docBlame] ChoiceRule.toFun ChoiceRule.aggregate

-- `C` consists of the `min n |I|` members of `I` of highest merit.
@[nolint docBlame]
def IsTopChoice {ι : Type*} (σ : ι → ℝ) (n : ℕ) (I C : Finset ι) : Prop :=
  C ⊆ I ∧ C.card = min n I.card ∧ ∀ i ∈ C, ∀ j ∈ I, j ∉ C → σ j < σ i

-- The open positions go to the applicants of highest merit, and each reserve category's positions
-- to its remaining members of highest merit.
@[nolint docBlame]
def IsOverAndAbove {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (σ : ι → ℝ) (ρ : ι → Option κ) (q : ℕ) (qRes : κ → ℕ)
    (C : ChoiceRule ρ q qRes) : Prop :=
  (∀ I, IsTopChoice σ (q - ∑ c, qRes c) I (C.toFun none I)) ∧
    ∀ c I, IsTopChoice σ (qRes c)
      (I.filter (fun i => ρ i = some c) \ C.toFun none I) (C.toFun (some c) I)

section TopByMerit

variable {ι : Type*} (σ : ι → ℝ) (hσnn : ∀ i, 0 ≤ σ i) (hσinj : Function.Injective σ)

-- The order of the individuals and an empty seat by merit: higher merit first, and the empty seat
-- last.
@[nolint docBlame]
def meritOrder : MathlibExt.Order.StrictTotalOrder (Option ι) where
  lt a b := b.elim (-1) σ < a.elim (-1) σ
  irrefl _ := lt_irrefl _
  trans h₁ h₂ := h₂.trans h₁
  total {a b} hab := by
    rcases a with _ | a <;> rcases b with _ | b
    · exact absurd rfl hab
    · exact Or.inr (lt_of_lt_of_le neg_one_lt_zero (hσnn b))
    · exact Or.inl (lt_of_lt_of_le neg_one_lt_zero (hσnn a))
    · have hne : σ a ≠ σ b := fun h => hab (congrArg some (hσinj h))
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inr h
      · exact Or.inl h

-- The `n` members of `I` of highest merit, or all of them if there are fewer.
@[nolint docBlame]
noncomputable def topByMerit (n : ℕ) (I : Finset ι) : Finset ι :=
  responsiveChoice (meritOrder σ hσnn hσinj) n I

theorem topByMerit_subset (n : ℕ) (I : Finset ι) : topByMerit σ hσnn hσinj n I ⊆ I :=
  fun _ hi => ((mem_responsiveChoice _ _ _ _).1 hi).1

-- The top members by merit are a top choice.
theorem isTopChoice_topByMerit (n : ℕ) (I : Finset ι) :
    IsTopChoice σ n I (topByMerit σ hσnn hσinj n I) := by
  classical
  refine ⟨topByMerit_subset σ hσnn hσinj n I, ?_, fun i hi j hj hjC => ?_⟩
  · have hacc : ∀ a ∈ I, (meritOrder σ hσnn hσinj).lt (some a) none :=
      fun a _ => lt_of_lt_of_le neg_one_lt_zero (hσnn a)
    rw [topByMerit, card_responsiveChoice, filter_true_of_mem hacc]
  · obtain ⟨-, -, hicard⟩ := (mem_responsiveChoice _ _ _ _).1 hi
    by_contra hlt
    have hgt : σ i < σ j :=
      lt_of_le_of_ne (not_lt.1 hlt) fun h => hjC (hσinj h ▸ hi)
    refine hjC ((mem_responsiveChoice _ _ _ _).2
      ⟨hj, lt_of_lt_of_le neg_one_lt_zero (hσnn j), lt_of_le_of_lt (card_le_card ?_) hicard⟩)
    intro a ha
    rw [mem_filter] at ha ⊢
    exact ⟨ha.1, hgt.trans ha.2⟩

end TopByMerit

/-- **Vertical reservations and the over-and-above choice rule.** Finitely many
individuals `ι` compete for `q` positions; each has a merit score `σ i ≥ 0`,
distinct across individuals. The reserve-eligible categories `κ` are finite.
Each individual belongs to exactly one reserve-eligible category (`ρ i = some c`)
or to the general category (`ρ i = none`). Each `c` reserves `qRes c` positions;
the remaining `q - ∑ c, qRes c` are open. Vertical position categories are indexed
by `Option κ`, where `none` means open positions, independently of the use of
`none` for general-category membership. Everyone is eligible for open positions;
only members of `c` are eligible for category-`c` positions.

A single-category choice function selects eligible applicants up to that category's
capacity. A `ChoiceRule` records these functions, their disjointness across
categories for every applicant pool, and their aggregate, fixed by `aggregate_eq`
to the union of the category selections.

The over-and-above choice rule fills open positions with the highest-merit members
of the applicant pool, then fills each reserve category from its remaining members
by merit. Each selection has cardinality exactly the minimum of its capacity and
its candidate pool's cardinality, and every selected individual strictly outranks
every unselected candidate. Reserve-eligible individuals chosen openly on merit
do not consume reserved positions, since they are removed from the reserve pools.

The capacity hypothesis `∑ c, qRes c ≤ q` makes the natural-number difference
`q - ∑ c, qRes c` the number of positions left after reservations, as in the source.
The construction does not use the capacity condition, which the statement keeps from the page.

Source: T. Sönmez and M. B. Yenmez, "Affirmative action in India via vertical,
horizontal, and overlapping reservations", Econometrica 90 (2022), 1143–1176, §2
(model), §2.1 (vertical reservations, Definition 1), §2.2 (Definitions 2–4 and the
over-and-above choice rule). https://doi.org/10.3982/ECTA17788 -/
noncomputable def overAndAboveChoiceRule
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (σ : ι → ℝ) (hσnn : ∀ i, 0 ≤ σ i) (hσinj : Function.Injective σ)
    (ρ : ι → Option κ) (q : ℕ) (qRes : κ → ℕ) (_hCap : ∑ c, qRes c ≤ q) :
    { C : ChoiceRule ρ q qRes // IsOverAndAbove σ ρ q qRes C } :=
  let top := topByMerit σ hσnn hσinj
  let openPick := fun I => top (q - ∑ c, qRes c) I
  let catPick := fun (c : κ) I => top (qRes c) (I.filter (fun i => ρ i = some c) \ openPick I)
  have hcat : ∀ c I, catPick c I ⊆ I.filter (fun i => ρ i = some c) \ openPick I :=
    fun c I => topByMerit_subset σ hσnn hσinj _ _
  ⟨{ toFun := fun v I => v.elim (openPick I) fun c => catPick c I
     mem_subset := fun v I => by
       cases v with
       | none => exact topByMerit_subset σ hσnn hσinj _ _
       | some c => exact (hcat c I).trans (sdiff_subset.trans (filter_subset _ _))
     mem_eligible := fun v I => by
       cases v with
       | none => exact subset_univ _
       | some c =>
         intro i hi
         have := hcat c I hi
         rw [mem_sdiff, mem_filter] at this
         exact mem_filter.2 ⟨mem_univ i, this.1.2⟩
     card_le := fun v I => by
       cases v with
       | none =>
         exact (isTopChoice_topByMerit σ hσnn hσinj _ I).2.1 ▸ min_le_left _ _
       | some c =>
         exact (isTopChoice_topByMerit σ hσnn hσinj _ _).2.1 ▸ min_le_left _ _
     pairwise_disjoint := fun I v v' hvv' => by
       -- category positions avoid the open picks, and categories have disjoint members
       have hopen : ∀ c, Disjoint (openPick I) (catPick c I) := fun c =>
         disjoint_left.2 fun i hi hc => (mem_sdiff.1 (hcat c I hc)).2 hi
       cases v with
       | none =>
         cases v' with
         | none => exact absurd rfl hvv'
         | some c' => exact hopen c'
       | some c =>
         cases v' with
         | none => exact (hopen c).symm
         | some c' =>
           refine disjoint_left.2 fun i hi hi' => hvv' ?_
           have h₁ := (mem_filter.1 (mem_sdiff.1 (hcat c I hi)).1).2
           have h₂ := (mem_filter.1 (mem_sdiff.1 (hcat c' I hi')).1).2
           exact h₁.symm.trans h₂
     aggregate := fun I => openPick I ∪ univ.biUnion fun c => catPick c I
     aggregate_eq := fun _ => rfl },
    ⟨fun I => isTopChoice_topByMerit σ hσnn hσinj _ I,
      fun c I => isTopChoice_topByMerit σ hσnn hσinj _ _⟩⟩

end MathlibExt.GameTheory.OverAndAboveChoiceRuleWanted
