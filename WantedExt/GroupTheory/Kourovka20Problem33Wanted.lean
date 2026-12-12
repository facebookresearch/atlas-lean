/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`KOU-20.33`), CC BY 4.0.
# A relativized Higman embedding theorem

Kourovka Notebook (Khukhro–Mazurov eds.), Problem 20.33 (A. Bauer; submitted by J. Grochow).

For `X ⊆ ℕ`, a set of words is computably enumerable with an `X` oracle if it is the domain of a
partial function recursive in the characteristic function of `X` (Mathlib's `RecursiveIn`). A
finitely generated group has an `X`-computable presentation if, for some finite generating family
`s : Fin k → G`, the set of relations (words over `s^{±1}`, as lists of letters `(i, true) = sᵢ`,
`(i, false) = sᵢ⁻¹`, that represent `1`) is computably enumerable with an `X` oracle. A free product
of `n` copies of `G` is `Monoid.CoprodI` of the constant family on `Fin n`. For computable `X`,
Higman's embedding theorem gives `G_X = ℤ`.
-/
module

public import Mathlib.Computability.RecursiveIn
public import Mathlib.Computability.Primrec.List
public import Mathlib.GroupTheory.CoprodI
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.GroupTheory.Finiteness
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.GroupTheory.Kourovka20Problem33Wanted

/-- The characteristic function of `X`, used as an oracle. -/
noncomputable def oracle (X : Set ℕ) : ℕ →. ℕ := fun n => by
  classical exact Part.some (if n ∈ X then 1 else 0)

/-- `S` is computably enumerable with an `X` oracle: it is the domain of a partial function
recursive in `X`. -/
def IsREIn (X : Set ℕ) {α : Type} [Primcodable α] (S : Set α) : Prop :=
  ∃ f : α →. ℕ, RecursiveIn {oracle X} f ∧ ∀ a, (f a).Dom ↔ a ∈ S

/-- `G` has an `X`-computable presentation: for some finite generating family, the set of
relations is computably enumerable with an `X` oracle. -/
def HasComputablePresentationIn (X : Set ℕ) (G : Type*) [Group G] : Prop :=
  ∃ (k : ℕ) (s : Fin k → G), Subgroup.closure (Set.range s) = ⊤ ∧
    IsREIn X {w : List (Fin k × Bool) | FreeGroup.lift s (FreeGroup.mk w) = 1}

/-- `H` embeds in a quotient of a free product of finitely many copies of `G` by the normal
closure of a finite subset. -/
def EmbedsInFinitelyRelatedFreePower (G H : Type) [Group G] [Group H] : Prop :=
  ∃ (n : ℕ) (S : Finset (Monoid.CoprodI fun _ : Fin n => G))
    (f : H →* Monoid.CoprodI (fun _ : Fin n => G) ⧸ Subgroup.normalClosure (S : Set _)),
    Function.Injective f

/-- Kourovka 20.33: for every `X ⊆ ℕ` there is a finitely generated group `G_X` with an
`X`-computable presentation such that a finitely generated group has an `X`-computable
presentation iff it embeds (as a finitely generated subgroup) in a quotient of a free product of
finitely many copies of `G_X` by the normal closure of a finite subset. -/
def conjecture : Prop :=
  ∀ X : Set ℕ, ∃ (G : Type) (_ : Group G), Group.FG G ∧ HasComputablePresentationIn X G ∧
    ∀ (H : Type) [Group H], Group.FG H →
      (HasComputablePresentationIn X H ↔ EmbedsInFinitelyRelatedFreePower G H)

-- Carried source audit `KOU-20.33` (see the Moved/ record).

/--
Claimed to hold (unrefereed): Yes (confirmed by E. Ingrosso). Kourovka Notebook v50 (2 Nov 2026), Problem 20.33
marked solved: see note; entry status dated 2026-10-20 cites the v48 (6 Oct) revision. This
records external mathematics; no external Lean proof was replayed or imported by this migration.
Source: The Kourovka Notebook, 21st edition, arXiv:1401.0300v50 (2 November 2026),
https://arxiv.org/abs/1401.0300v50. Moved from
`OpenConjectures/GroupTheory/Kourovka20Problem33`.
-/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.GroupTheory.Kourovka20Problem33Wanted
