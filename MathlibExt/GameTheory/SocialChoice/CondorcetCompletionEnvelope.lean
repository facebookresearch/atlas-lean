/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Extension.Linear
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-! # Possible and necessary Condorcet winners with partial preferences -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.CondorcetCompletionEnvelope

open Finset

private theorem upperOrder {X : Type*} (R : X → X → Prop) (h : IsPartialOrder X R) (a : X) :
    ∃ S : X → X → Prop, IsLinearOrder X S ∧ (∀ i j, R i j → S i j) ∧
      ∀ b ≠ a, S a b ↔ ¬R b a := by
  let Q := fun x y => R x y ∨ R x a ∧ ¬R y a
  have tr := h.trans; have anti := h.antisymm
  let order : IsPartialOrder X Q := {
    refl := fun x => Or.inl (h.refl x)
    trans := by dsimp [Q]; grind
    antisymm := by dsimp [Q]; grind }
  obtain ⟨S, lin, ext⟩ := extend_partialOrder Q
  refine ⟨S, lin, fun i j r => ext _ _ (Or.inl r), ?_⟩; intro b ne; constructor
  · intro s pred; exact ne (lin.antisymm b a (ext _ _ (Or.inl pred)) s)
  · intro notPred; exact ext _ _ (Or.inr ⟨h.refl a, notPred⟩)

private theorem lowerOrder {X : Type*} (R : X → X → Prop) (h : IsPartialOrder X R) (a : X) :
    ∃ S : X → X → Prop, IsLinearOrder X S ∧ (∀ i j, R i j → S i j) ∧
      ∀ b ≠ a, S a b ↔ R a b := by
  let D := fun x y => R y x
  have rev : IsPartialOrder X D := {
    refl := h.refl
    trans := fun _ _ _ u v => h.trans _ _ _ v u
    antisymm := fun _ _ u v => h.antisymm _ _ v u }
  obtain ⟨L, lin, ext, top⟩ := upperOrder D rev a
  let S := fun x y => L y x
  have ord : IsLinearOrder X S := {
    refl := lin.refl
    trans := fun _ _ _ u v => lin.trans _ _ _ v u
    antisymm := fun _ _ u v => lin.antisymm _ _ v u
    total := fun x y => (lin.total x y).symm }
  refine ⟨S, ord, fun i j h => ext j i h, ?_⟩; intro b ne; constructor
  · intro s; by_contra missing; exact ne (lin.antisymm _ _ s ((top b ne).2 missing))
  · exact ext b a

/-- **Number of supporters.** In a finite electorate, count the voters satisfying a proposed
pairwise comparison. For different candidates an extension of a non-strict partial ranking
counts exactly one orientation on each completed ballot. A strict majority means twice the
count exceeds the size of the electorate, so an even-electorate tie is not a victory.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §13.5, p. 220, gives the pairwise Condorcet
criterion. The partial-ballot convention is defined here. -/
def votes {V : Type*} [Fintype V] (P : V → Prop) : ℕ := by
  classical
  exact (univ.filter P).card

private theorem monoVotes {V : Type*} [Fintype V] {P Q : V → Prop} (h : ∀ i, P i → Q i) :
    votes P ≤ votes Q := by
  classical
  unfold votes; apply card_le_card; intro i hi
  exact mem_filter.mpr ⟨mem_univ _, h i (mem_filter.mp hi).2⟩

/-- **Exact completion envelopes for strict pairwise victory.** Each voter supplies a partial
order. Fix a candidate $a$. Some completion makes $a$ a strict Condorcet winner exactly
when, against each rival $b$, a strict majority does not require $b$ above $a$. Every
completion makes $a$ a strict winner exactly when a strict majority already requires $a$
above each rival. Both envelopes are simultaneous across all rivals: for the given $a$ a
single favorable profile and a single unfavorable profile realize all individual extremes.
No independence model for missing comparisons is assumed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §13.5, p. 220, describes winning all pairwise
contests on ranked ballots. The partial-order completion characterizations are proved here. -/
theorem envelopes {V X : Type*} [Fintype V] (R : V → X → X → Prop)
    (partialBallot : ∀ v, IsPartialOrder X (R v)) (a : X) :
    let ok := fun S : V → X → X → Prop =>
      ∀ v, IsLinearOrder X (S v) ∧ ∀ i j, R v i j → S v i j
    let wins := fun S : V → X → X → Prop =>
      ∀ b ≠ a, Fintype.card V < 2 * votes (fun v => S v a b)
    ((∃ S, ok S ∧ wins S) ↔ ∀ b ≠ a, Fintype.card V < 2 * votes (fun v => ¬R v b a)) ∧
      ((∀ S, ok S → wins S) ↔ ∀ b ≠ a, Fintype.card V < 2 * votes (fun v => R v a b)) := by
  classical
  intro ok wins
  choose best hb be bt using fun v => upperOrder (R v) (partialBallot v) a
  choose last hl le lt using fun v => lowerOrder (R v) (partialBallot v) a
  constructor
  · constructor
    · rintro ⟨S, valid, win⟩ b ne
      have sub := monoVotes (P := fun v => S v a b) (Q := fun v => ¬R v b a) (fun v h pred =>
        ne ((valid v).1.antisymm _ _ ((valid v).2 b a pred) h))
      have := win b ne; omega
    · intro possible; refine ⟨best, fun v => ⟨hb v, be v⟩, ?_⟩; intro b ne
      simpa only [fun v => bt v b ne] using possible b ne
  · constructor
    · intro all b ne; have win := all last (fun v => ⟨hl v, le v⟩) b ne
      simpa only [fun v => lt v b ne] using win
    · intro necessary S valid b ne
      have sub := monoVotes (P := fun v => R v a b) (Q := fun v => S v a b)
        (fun v => (valid v).2 a b)
      have := necessary b ne; omega

end MathlibExt.GameTheory.CondorcetCompletionEnvelope
