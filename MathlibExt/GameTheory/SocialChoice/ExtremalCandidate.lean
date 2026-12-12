/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SocialChoice.Arrow
public import MathlibExt.GameTheory.SocialChoice.ArrowImpossibility
import Mathlib.Logic.Equiv.Basic

public section

namespace MathlibExt.GameTheory.SocialChoice.ExtremalCandidate

open ArrowWanted

/-- **Extremal rank.** For a strict preference relation $R$, a candidate is extremal when
it is strictly above every other candidate or strictly below every other candidate. The end
of the ranking need not be the same for all voters.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors’ version of 13 December 2016, §13.7, Lemma 13.7.1, p. 224, for strictly highest or strictly
lowest rank. The predicate on an arbitrary relation, without order or finiteness hypotheses,
is defined here. -/
@[expose] def Extremal {A : Type*} (R : A → A → Prop) (b : A) : Prop :=
  (∀ a, a ≠ b → R b a) ∨ (∀ a, a ≠ b → R a b)

private def pull {A : Type*} (r : StrictTotalOrder A) (e : A ≃ A) : StrictTotalOrder A :=
  StrictTotalOrder.mk (fun a b => r.lt (e a) (e b)) (fun a => r.irrefl (e a))
    (fun h k => r.trans h k) (fun h => r.total (e.injective.ne h))

private theorem asym {A : Type*} (r : StrictTotalOrder A) {x y} (h : r.lt x y) : ¬ r.lt y x :=
  fun k => r.irrefl x (r.trans h k)

/-- **Extremal candidate lemma.** For an unrestricted rule on strict rankings that is unanimous
and independent of irrelevant alternatives, a candidate ranked first or last by every voter
is ranked first or last by society. The voters may disagree on which end it belongs to.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §13.7, Lemma 13.7.1, p. 224, for finite rankings;
the statement without cardinality restrictions is proved here. -/
theorem extremal_social_rank {A V : Type*} (F : SocialWelfareFunction A V) (unanim : IsPareto F)
    (iia : IsIIA F) (P : Profile A V) (b : A) (he : ∀ i, Extremal (P i).lt b) :
    Extremal (F P).lt b := by
  classical
  by_contra h
  obtain ⟨ht, hb⟩ := not_or.mp h
  obtain ⟨a, h₁⟩ := Classical.not_forall.mp ht
  obtain ⟨ha, hnba⟩ := not_imp.mp h₁
  obtain ⟨c, h₂⟩ := Classical.not_forall.mp hb
  obtain ⟨hc, hncb⟩ := not_imp.mp h₂
  have hab := ((F P).total ha).resolve_right hnba
  have hbc := ((F P).total hc.symm).resolve_right hncb
  have hac : a ≠ c := by
    rintro rfl
    exact (F P).irrefl a ((F P).trans hab hbc)
  let flip := Equiv.swap a c
  let Q : Profile A V := fun i => if (P i).lt c a then P i else pull (P i) flip
  have eb : flip b = b := Equiv.swap_apply_of_ne_of_ne ha.symm hc.symm
  have keep (i : V) (x : A) (hx : x ≠ b) :
      ((P i).lt x b ↔ (Q i).lt x b) ∧ ((P i).lt b x ↔ (Q i).lt b x) := by
    by_cases hca : (P i).lt c a
    · simp [Q, hca]
    · simp only [Q, hca, ↓reduceIte]
      change ((P i).lt x b ↔ (P i).lt (flip x) (flip b)) ∧ _
      change _ ∧ ((P i).lt b x ↔ (P i).lt (flip b) (flip x))
      rw [eb]; have hxb : flip x ≠ b := fun h => hx (flip.injective (h.trans eb.symm))
      rcases he i with top | bot
      · simp [top x hx, top _ hxb, asym _ (top x hx), asym _ (top _ hxb)]
      · simp [bot x hx, bot _ hxb, asym _ (bot x hx), asym _ (bot _ hxb)]
  have hca : (F Q).lt c a := unanim Q c a fun i => by
    by_cases e : (P i).lt c a
    · simp [Q, e]
    · have k := ((P i).total hac).resolve_right e
      simp only [Q, e, ↓reduceIte]
      change (P i).lt ((Equiv.swap a c) c) ((Equiv.swap a c) a)
      simpa using k
  exact asym _ hca ((F Q).trans ((iia P Q a b (fun i => (keep i a ha).1)).mp hab)
    ((iia P Q b c (fun i => (keep i c hc).2)).mp hbc))

/-- **Extremal candidate lemma with ties.** Suppose a finite nonempty electorate ranks at
least three alternatives by total preorders. If an unrestricted social ranking rule returns
total preorders, respects unanimous strict preference and satisfies independence of pairwise
comparisons, then a candidate strictly first or strictly last for each voter must be strictly
first or strictly last socially. No cardinal utility or tie-breaking convention is needed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors’ version of 13 December 2016, §13.7, Lemma 13.7.1 and its introduction, p. 224, explicitly
include ties; the notes on p. 230 describe total preorders. The version with an arbitrary
alternative type containing at least three candidates and a finite nonempty electorate,
and its deduction from the formal Arrow theorem, are proved here. -/
theorem extremal_social_rank_with_ties {A V : Type} (E : Finset V) (hne : E.Nonempty)
    (three : ∃ a b c : A, a ≠ b ∧ a ≠ c ∧ b ≠ c)
    (F : (V → A → A → Prop) → A → A → Prop) :
    let admiss := fun P : V → A → A → Prop =>
      ∀ i ∈ E, IsPreorder A (P i) ∧ ∀ a b, P i a b ∨ P i b a
    let strict := fun (r : A → A → Prop) a b => r a b ∧ ¬ r b a
    (∀ P, admiss P → IsPreorder A (F P) ∧ ∀ a b, F P a b ∨ F P b a) →
    (∀ P a b, admiss P → (∀ i ∈ E, strict (P i) a b) → strict (F P) a b) →
    (∀ P Q a b, admiss P → admiss Q →
      (∀ i ∈ E, (P i a b ↔ Q i a b) ∧ (P i b a ↔ Q i b a)) →
        (F P a b ↔ F Q a b) ∧ (F P b a ↔ F Q b a)) →
    ∀ P, admiss P → ∀ b, (∀ i ∈ E, Extremal (strict (P i)) b) → Extremal (strict (F P)) b := by
  classical
  intro admiss strict domain pareto iia P hp b he
  by_contra hn
  apply MetaMathlibExt.arrowImpossibility E F three hne domain pareto iia
  intro d hd
  by_contra! soc
  apply hn
  rcases he d hd with h | h
  · left; intro a ha; exact soc P b a hp (h a ha)
  · right; intro a ha; exact soc P a b hp (h a ha)

end MathlibExt.GameTheory.SocialChoice.ExtremalCandidate
