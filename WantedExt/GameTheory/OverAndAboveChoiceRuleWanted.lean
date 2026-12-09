/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace MathlibExt.GameTheory.OverAndAboveChoiceRuleWanted

open scoped BigOperators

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

def IsTopChoice {ι : Type*} (σ : ι → ℝ) (n : ℕ) (I C : Finset ι) : Prop :=
  C ⊆ I ∧ C.card = min n I.card ∧ ∀ i ∈ C, ∀ j ∈ I, j ∉ C → σ j < σ i

def IsOverAndAbove {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (σ : ι → ℝ) (ρ : ι → Option κ) (q : ℕ) (qRes : κ → ℕ)
    (C : ChoiceRule ρ q qRes) : Prop :=
  (∀ I, IsTopChoice σ (q - ∑ c, qRes c) I (C.toFun none I)) ∧
    ∀ c I, IsTopChoice σ (qRes c)
      (I.filter (fun i => ρ i = some c) \ C.toFun none I) (C.toFun (some c) I)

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

Source: T. Sönmez and M. B. Yenmez, "Affirmative action in India via vertical,
horizontal, and overlapping reservations", Econometrica 90 (2022), 1143–1176, §2
(model), §2.1 (vertical reservations, Definition 1), §2.2 (Definitions 2–4 and the
over-and-above choice rule). https://doi.org/10.3982/ECTA17788 -/
def_wanted overAndAboveChoiceRule
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (σ : ι → ℝ) (hσnn : ∀ i, 0 ≤ σ i) (hσinj : Function.Injective σ)
    (ρ : ι → Option κ) (q : ℕ) (qRes : κ → ℕ) (hCap : ∑ c, qRes c ≤ q) :
    { C : ChoiceRule ρ q qRes // IsOverAndAbove σ ρ q qRes C }

end MathlibExt.GameTheory.OverAndAboveChoiceRuleWanted
