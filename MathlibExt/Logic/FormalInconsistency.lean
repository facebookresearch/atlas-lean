/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Finite.Basic

/-!
# Paraconsistency and formal inconsistency

These notions concern derivability from a set of formulas, not a particular proof calculus or
truth table. Negation need not be classical, injective, or involutive. Gentle explosion has
both an explosion clause and a nontriviality clause; the latter rules out simply adding a
bottom particle as a purported consistency assumption.

## References

* W. A. Carnielli and J. Marcos, *A taxonomy of C-systems*, §§2.1–2.4, 2.6 (2002).
-/

@[expose] public section

namespace MathlibExt.Logic.FormalInconsistency

variable {F : Type*} (entails : Set F → F → Prop) (neg : F → F)

/-- A theory derives every formula. -/
def TrivialTheory (Γ : Set F) : Prop := ∀ b, entails Γ b

/-- A contradictory theory derives a formula and its negation. -/
def ContradictoryTheory (Γ : Set F) : Prop := ∃ a, entails Γ a ∧ entails Γ (neg a)

/-- Every explicit contradiction added to `Γ` makes it trivial. -/
def ExplosiveTheory (Γ : Set F) : Prop := ∀ a, TrivialTheory entails (insert a (insert (neg a) Γ))

/-- Some finite premise set entails every formula. -/
def FinitelyTrivializable : Prop := ∃ Γ : Set F, Γ.Finite ∧ TrivialTheory entails Γ

/-- Adding the bottom particle `c` makes any theory trivial. -/
def IsBottomParticle (c : F) : Prop := ∀ Γ : Set F, TrivialTheory entails (insert c Γ)

/-- Paraconsistency (PL1): some contradictory theory is not trivial. -/
def Paraconsistent : Prop :=
  ∃ Γ : Set F, ContradictoryTheory entails neg Γ ∧ ¬ TrivialTheory entails Γ

/-- Under reflexivity and contextual cut, a contradictory nontrivial theory exists exactly when
some theory fails explosion (PL1 iff PL2, Carnielli–Marcos, Fact 2.7). No monotonicity axiom is
needed for this equivalence. -/
theorem paraconsistent_iff_not_explosive
    (refl : ∀ (Γ : Set F) (a : F), a ∈ Γ → entails Γ a)
    (cut : ∀ (Γ Δ : Set F) (a b : F), entails Δ a → entails (insert a Γ) b → entails (Δ ∪ Γ) b) :
    Paraconsistent entails neg ↔ ¬ ∀ Γ : Set F, ExplosiveTheory entails neg Γ := by
  constructor
  · rintro ⟨Γ, ⟨a, ha, hna⟩, hn⟩ hex
    apply hn
    intro b
    have h := cut (insert (neg a) Γ) Γ a b ha (hex Γ a b)
    have h' : entails (insert (neg a) Γ) b := by simpa [Set.union_insert] using h
    simpa using cut Γ Γ (neg a) b hna h'
  · intro hn
    by_contra hp
    apply hn
    intro Γ a
    by_contra ht
    apply hp
    refine ⟨insert a (insert (neg a) Γ), ⟨a, refl _ _ (by simp), refl _ _ (by simp)⟩, ht⟩

/-- The consistency premises `Δ a` permit a contradiction to explode. For at least one `a`,
neither sign alone trivializes those premises. The witness in this latter clause is shared by
both signs and does not depend on the background theory. -/
def GentlyExplosiveTheory (Δ : F → Set F) (Γ : Set F) : Prop :=
  (∃ a, ¬ TrivialTheory entails (insert a (Δ a)) ∧ ¬ TrivialTheory entails (insert (neg a) (Δ a))) ∧
  ∀ a, TrivialTheory entails (insert a (insert (neg a) (Γ ∪ Δ a)))

/-- A logic of formal inconsistency, relative to consistency premises `Δ`, rejects unrestricted
explosion, but every theory is gently explosive. This does not require `Δ a` to be finite. -/
def IsLFI (Δ : F → Set F) : Prop :=
  (¬ ∀ Γ : Set F, ExplosiveTheory entails neg Γ) ∧
    ∀ Γ : Set F, GentlyExplosiveTheory entails neg Δ Γ

/-- Finite gentle explosion requires a finite set of consistency premises for every formula. -/
def FinitelyGentlyExplosive (Δ : F → Set F) : Prop :=
  (∀ a, (Δ a).Finite) ∧ ∀ Γ : Set F, GentlyExplosiveTheory entails neg Δ Γ

/-- A unary object-language consistency connective gives singleton consistency premises.
Consequently every LFI presented this way is finitely gently explosive. -/
theorem finitelyGentlyExplosive_of_consistencyOperator (cons : F → F)
    (h : IsLFI entails neg (fun a => {cons a})) :
    FinitelyGentlyExplosive entails neg (fun a => {cons a}) :=
  ⟨fun _ => Set.finite_singleton _, h.2⟩

/-- Two consequence relations preserve the same positive fragment if the negation-free
formulas agree and all consequences with premises and conclusion in that fragment agree. The
ambient type is a common container for formulas of the two languages. -/
def PositivelyPreserving (other : Set F → F → Prop) (positive₁ positive₂ : Set F) : Prop :=
  positive₁ = positive₂ ∧ ∀ Γ ⊆ positive₁, ∀ a ∈ positive₁, entails Γ a ↔ other Γ a

/-- A unary consistency presentation of a C-system over a nonparaconsistent base logic.
`operators` is the set of unary operations actually expressible in the object language
(primitive or derived), not the set of all functions on formulas. Positive formulas live in
one common syntax so that agreeing on them has its literal meaning. -/
def IsCSystemWithConsistencyOver (base : Set F → F → Prop) (baseNeg : F → F)
    (operators : Set (F → F)) (positive basePositive : Set F) : Prop :=
  (∃ cons ∈ operators, IsLFI entails neg (fun a => {cons a})) ∧
    ¬ Paraconsistent base baseNeg ∧ PositivelyPreserving entails base positive basePositive

/-- The derived consistency formula `(a → ⊥) ∨ (¬a → ⊥)` makes contradictions explosive:
reason by cases on its two implications and use the bottom particle in each case. `casesOr`,
modus ponens and cut are rules of the consequence relation, not assumptions of explosion. -/
theorem trivial_of_disjunctive_consistency {imp disj : F → F → F} {bot : F}
    (hbot : IsBottomParticle entails bot)
    (hyp : ∀ (Γ : Set F) (a : F), a ∈ Γ → entails Γ a)
    (cut : ∀ (Γ : Set F) (a b : F), entails Γ a → entails (insert a Γ) b → entails Γ b)
    (mp : ∀ (Γ : Set F) (a b : F), entails Γ a → entails Γ (imp a b) → entails Γ b)
    (casesOr : ∀ (Γ : Set F) (a b c : F), entails Γ (disj a b) →
      entails (insert a Γ) c → entails (insert b Γ) c → entails Γ c)
    (Γ : Set F) (a : F) :
    TrivialTheory entails
      (insert a (insert (neg a) (Γ ∪ {disj (imp a bot) (imp (neg a) bot)}))) := by
  let Θ := insert a (insert (neg a) (Γ ∪ {disj (imp a bot) (imp (neg a) bot)}))
  intro b
  refine cut Θ bot b ?_ (hbot Θ b)
  refine casesOr Θ (imp a bot) (imp (neg a) bot) bot (hyp Θ _ (by simp [Θ])) ?_ ?_
  · apply mp _ a bot <;> apply hyp <;> simp [Θ]
  · apply mp _ (neg a) bot <;> apply hyp <;> simp [Θ]

end MathlibExt.Logic.FormalInconsistency
