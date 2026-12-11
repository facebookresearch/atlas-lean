/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SocialChoice.ArrowUnanimity
public import MathlibExt.GameTheory.SocialChoice.GibbardSatterthwaite
import Mathlib.Data.Fintype.EquivFin

@[expose] public section

namespace MathlibExt.GameTheory.SocialChoice.PivotalVoter

open ArrowWanted

variable {A V : Type*}

private abbrev First (r : StrictTotalOrder A) (b : A) :=
  GibbardSatterthwaiteWanted.IsTopRanked r b
private abbrev Last (r : StrictTotalOrder A) (b : A) := ∀ a, a ≠ b → r.lt a b

/-- **Pivotal voter for a candidate.** Two profiles place $b$ first or last on every ballot.
Only voter $v$ changes their ballot, moving $b$ from last to first without changing the order
of any two other candidates. The social order also moves $b$ from last to first.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors’ version of 13 December 2016, §13.7, Definition 13.7.2, p. 224, for the extremal ballots and
the social reversal when one voter moves the candidate from last to first. This strict-order
predicate is defined here without cardinality restrictions on voters or candidates. -/
def IsPivotal (F : SocialWelfareFunction A V) (v : V) (b : A) : Prop :=
  ∃ p q : Profile A V,
    (∀ i, (GibbardSatterthwaiteWanted.IsTopRanked (p i) b ∨ ∀ a, a ≠ b → (p i).lt a b) ∧
      (GibbardSatterthwaiteWanted.IsTopRanked (q i) b ∨ ∀ a, a ≠ b → (q i).lt a b)) ∧
    (∀ i, i ≠ v → p i = q i) ∧ (∀ a c, a ≠ b → c ≠ b → ((p v).lt a c ↔ (q v).lt a c)) ∧
    (∀ a, a ≠ b → (p v).lt a b) ∧ GibbardSatterthwaiteWanted.IsTopRanked (q v) b ∧
    (∀ a, a ≠ b → (F p).lt a b) ∧ GibbardSatterthwaiteWanted.IsTopRanked (F q) b

private def byRank (rank : A → ℕ) (hinj : Function.Injective rank) : StrictTotalOrder A :=
  StrictTotalOrder.mk (fun a b => rank a < rank b) (fun _ => Nat.lt_irrefl _) Nat.lt_trans
    (fun h => lt_or_gt_of_ne (hinj.ne h))

private theorem endpoints [Finite A] (b : A) : ∃ r s : StrictTotalOrder A,
    Last r b ∧ First s b ∧ ∀ a c, a ≠ b → c ≠ b → (r.lt a c ↔ s.lt a c) := by
  classical
  let _ := Fintype.ofFinite A
  let e := Fintype.equivFin A
  let lo a := if a = b then Fintype.card A else (e a).val
  let hi a := if a = b then 0 else (e a).val + 1
  have inj : Function.Injective (fun a => (e a).val) := Fin.val_injective.comp e.injective
  have il : Function.Injective lo := by
    intro x y h; by_cases hx : x = b <;> by_cases hy : y = b
    · exact hx.trans hy.symm
    · apply False.elim; apply (e y).isLt.ne
      simpa only [lo, hx, hy, ite_true, ite_false] using h.symm
    · apply False.elim; apply (e x).isLt.ne
      simpa only [lo, hx, hy, ite_true, ite_false] using h
    · apply inj; simpa [lo, hx, hy] using h
  have ih : Function.Injective hi := by
    intro x y h; by_cases hx : x = b <;> by_cases hy : y = b
    · exact hx.trans hy.symm
    · simp [hi, hx, hy] at h
    · simp [hi, hx, hy] at h
    · apply inj; simpa [hi, hx, hy] using h
  refine ⟨byRank lo il, byRank hi ih, ?_, ?_, ?_⟩
  · intro a ha; change lo a < lo b; simp [lo, ha]
  · intro a ha; change hi b < hi a; simp [hi, ha]
  · intro a c ha hc; change lo a < lo c ↔ hi a < hi c; simp [lo, hi, ha, hc]

/-- **Every candidate has a pivotal voter.** In an unrestricted strict-ranking election with
finitely many, and at least three, alternatives and a finite nonempty electorate, unanimity
and pairwise independence guarantee that for every $b$ some voter can move it from last to
first socially by making just that change on their ballot in a suitable extremal profile.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §13.7, Definition 13.7.2 and Lemma 13.7.3, pp. 224–225,
for the strict-ranking domain. -/
theorem exists_pivotal [Finite A] [Finite V] [Nonempty V]
    (three : ∃ a b c : A, a ≠ b ∧ a ≠ c ∧ b ≠ c) (F : SocialWelfareFunction A V)
    (hp : IsPareto F) (hi : IsIIA F) (b : A) : ∃ v, IsPivotal F v b := by
  classical
  obtain ⟨v, hv⟩ := arrow_impossibility_general three F hp hi
  have rule := (isDictator_iff_eq_ballot F v).mp hv
  obtain ⟨r, s, hr, hs, hagree⟩ := endpoints b
  let p : Profile A V := fun _ => r
  let q := Function.update p v s
  have qv : q v = s := Function.update_self ..
  refine ⟨v, p, q, fun i => ⟨Or.inr hr, ?_⟩, ?_, ?_, hr, qv ▸ hs, ?_, ?_⟩
  · by_cases h : i = v
    · subst i; exact Or.inl (qv ▸ hs)
    · rw [show q i = p i from Function.update_of_ne h ..]; exact Or.inr hr
  · intro i h; exact (Function.update_of_ne h ..).symm
  · rw [qv]; exact hagree
  · rw [rule p]; exact hr
  · rw [rule q, qv]; exact hs

/-- **A pivotal voter dictates the comparisons not involving the pivot.** Take finitely many,
and at least three, alternatives and a finite nonempty electorate. Under unanimity and pairwise
independence on the unrestricted strict domain, if $v$ is pivotal for $b$, then for every
profile the social ranking follows $v$ on every pair of alternatives other than $b$.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §13.7, Lemma 13.7.4, pp. 225–226, for strict rankings. -/
theorem pivotal_dictates_other_pairs [Finite A] [Finite V] [Nonempty V]
    (three : ∃ a b c : A, a ≠ b ∧ a ≠ c ∧ b ≠ c) (F : SocialWelfareFunction A V)
    (hp : IsPareto F) (hi : IsIIA F) {b : A} {v : V} (hv : IsPivotal F v b) :
    ∀ (p : Profile A V) (a c : A), a ≠ b → c ≠ b → (p v).lt a c → (F p).lt a c := by
  obtain ⟨d, hd⟩ := arrow_impossibility_general three F hp hi
  have rule := (isDictator_iff_eq_ballot F d).mp hd
  obtain ⟨p, q, _, fix, _, _, _, bot, top⟩ := hv
  intro R a c ha _ h
  suffices d = v by subst d; exact hd R a c h
  by_contra ne
  have hba := top a ha
  have hab := bot a ha
  rw [rule p, fix d ne, ← rule q] at hab
  exact (F q).irrefl b ((F q).trans hba hab)

end MathlibExt.GameTheory.SocialChoice.PivotalVoter
