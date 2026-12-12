/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.ConjunctiveQueryCores
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.Choose

/-!
# Equivalent unions of conjunctive queries with constants

This file extends `CSLibExt.Databases.ConjunctiveQueryCores` without changing it. Unions of
conjunctive queries with constants are lists of queries, and their containment is `UContained`.
A union is nonredundant when no disjunct is contained in a disjunct at a different position.

* `length_eq_of_nonredundant_of_ucontained`: two nonredundant unions that are contained in each
  other have the same number of disjuncts, and each disjunct of either union is contained in a
  disjunct of the other in both directions.
* `not_uequivalent_of_incomparable`: the union of two queries neither of which is contained in
  the other is equivalent to no single query.

Assignments range over all of `ℕ`, as in `Contained`.

## References

* Y. Sagiv and M. Yannakakis, *Equivalences among relational expressions with the union and
  difference operators*, Journal of the ACM 27(4):633–655, 1980.
* S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995,
  Exercises 6.14 and 6.15.
-/

@[expose] public section

namespace Cslib.Databases.ConjunctiveQueries.WithConstants

/-- Containment of queries with constants is transitive. -/
private theorem contained_trans {Q₁ Q₂ Q₃ : Query} (h₁₂ : Contained Q₁ Q₂)
    (h₂₃ : Contained Q₂ Q₃) : Contained Q₁ Q₃ := by
  intro D σ hσ
  obtain ⟨τ, hτ, hτhead⟩ := h₁₂ D σ hσ
  obtain ⟨ρ, hρ, hρhead⟩ := h₂₃ D τ hτ
  exact ⟨ρ, hρ, hρhead.trans hτhead⟩

/-- A disjunct of `U`, when `U` is contained in `U'`, is contained in a disjunct of `U'`, given by
its position. -/
private theorem exists_get_contained {U U' : List Query} (h : UContained U U')
    (i : Fin U.length) : ∃ j : Fin U'.length, Contained (U.get i) (U'.get j) := by
  obtain ⟨q', hq', hc⟩ := (ucontained_iff U U').mp h _ (List.mem_iff_get.mpr ⟨i, rfl⟩)
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hq'
  exact ⟨j, hc⟩

/-- **Equivalent nonredundant unions of conjunctive queries.** Let `U` and `U'` be lists of
conjunctive queries with constants, each nonredundant: no disjunct is contained in a disjunct at
a different position. If `U` and `U'` are contained in each other, then they have the same
length, every disjunct of `U` is contained in some disjunct of `U'` in both directions, and every
disjunct of `U'` is contained in some disjunct of `U` in both directions. Compare Abiteboul, Hull
and Vianu, *Foundations of Databases*, Exercise 6.14(b). -/
theorem length_eq_of_nonredundant_of_ucontained {U U' : List Query}
    (hUU' : UContained U U') (hU'U : UContained U' U)
    (hU : ∀ i j : Fin U.length, i ≠ j → ¬ Contained (U.get i) (U.get j))
    (hU' : ∀ i j : Fin U'.length, i ≠ j → ¬ Contained (U'.get i) (U'.get j)) :
    U.length = U'.length ∧
      (∀ q ∈ U, ∃ q' ∈ U', Contained q q' ∧ Contained q' q) ∧
      ∀ q' ∈ U', ∃ q ∈ U, Contained q' q ∧ Contained q q' := by
  choose f hf using exists_get_contained hUU'
  choose g hg using exists_get_contained hU'U
  have hgf : ∀ i, g (f i) = i := by
    intro i
    by_contra hne
    exact hU i (g (f i)) (fun h => hne h.symm) (contained_trans (hf i) (hg (f i)))
  have hfg : ∀ j, f (g j) = j := by
    intro j
    by_contra hne
    exact hU' j (f (g j)) (fun h => hne h.symm) (contained_trans (hg j) (hf (g j)))
  let e : Fin U.length ≃ Fin U'.length := ⟨f, g, hgf, hfg⟩
  refine ⟨by simpa using Fintype.card_congr e, ?_, ?_⟩
  · intro q hq
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hq
    refine ⟨U'.get (f i), List.mem_iff_get.mpr ⟨_, rfl⟩, hf i, ?_⟩
    have h := hg (f i)
    rw [hgf i] at h
    exact h
  · intro q' hq'
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hq'
    refine ⟨U.get (g j), List.mem_iff_get.mpr ⟨_, rfl⟩, hg j, ?_⟩
    have h := hf (g j)
    rw [hfg j] at h
    exact h

/-- **A union of two incomparable conjunctive queries is equivalent to no conjunctive query.** Let
`q₁` and `q₂` be conjunctive queries with constants neither of which is contained in the other.
Then no conjunctive query `q` is both contained in the union of `q₁` and `q₂` and contains it.
Compare Abiteboul, Hull and Vianu, *Foundations of Databases*, Exercise 6.15; this sufficient
condition is derived here. -/
theorem not_uequivalent_of_incomparable {q₁ q₂ : Query} (h₁₂ : ¬ Contained q₁ q₂)
    (h₂₁ : ¬ Contained q₂ q₁) (q : Query) :
    ¬ (UContained [q] [q₁, q₂] ∧ UContained [q₁, q₂] [q]) := by
  rintro ⟨h, h'⟩
  obtain ⟨p, hp, hqp⟩ := (ucontained_iff [q] [q₁, q₂]).mp h q (by simp)
  obtain ⟨r₁, hr₁, h₁⟩ := (ucontained_iff [q₁, q₂] [q]).mp h' q₁ (by simp)
  obtain ⟨r₂, hr₂, h₂⟩ := (ucontained_iff [q₁, q₂] [q]).mp h' q₂ (by simp)
  rw [List.mem_singleton] at hr₁ hr₂
  subst hr₁ hr₂
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl
  · exact h₂₁ (contained_trans h₂ hqp)
  · exact h₁₂ (contained_trans h₁ hqp)

end Cslib.Databases.ConjunctiveQueries.WithConstants
