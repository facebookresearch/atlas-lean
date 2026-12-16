/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LogicProgramming.LeastHerbrandModel

/-!
# Two-stage computation of the least Herbrand model

This file is about ground definite programs: sets of ground definite clauses over a type `α` of
ground atoms, as in `CSLibExt.Languages.LogicProgramming.LeastHerbrandModel`. Let `P₁` and `P₂` be
such sets, and suppose that no head of a clause of `P₂` occurs in the body of a clause of `P₁`.
Then the least Herbrand model of `P₁ ∪ P₂` can be computed in two stages: first the least model
`M₁` of `P₁`, then the least model of `P₂` over the input `M₁`, that is, of `P₂` together with
the facts `a ←` for `a ∈ M₁`.

## Main definitions

- `factClauses I`: the facts `a ←` for the atoms `a ∈ I`.

## Main results

- `leastModel_union_eq_twoStage`: the two-stage computation of `leastModel (P₁ ∪ P₂)`.

## References

* [S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995
  (Section 15.2, Lemma 15.2.9)][abiteboul1995foundations].
-/

@[expose] public section

namespace Cslib.LogicProgramming

variable {α : Type*}

/-- **Facts of a set of atoms.** For a set $I$ of ground atoms, the set of facts $a \leftarrow$
(definite clauses with head $a$ and empty body) for $a \in I$.

Source: defined here. -/
def factClauses (I : Set α) : Set (DefiniteClause α) :=
  (fun a ↦ ⟨a, []⟩) '' I

/-- **Membership in the facts of a set of atoms.** For a set $I$ of ground atoms, a ground definite
clause is one of the facts $a \leftarrow$ ($a \in I$) if and only if its head lies in $I$ and its
body is empty.

Source: derived here. -/
theorem mem_factClauses {I : Set α} {c : DefiniteClause α} :
    c ∈ factClauses I ↔ c.head ∈ I ∧ c.body = [] := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨ha, rfl⟩
  · rintro ⟨ha, hb⟩
    exact ⟨c.head, ha, by cases c; simp_all⟩

/-- **A set containing $I$ is a model of the facts of $I$.** For sets $I, J$ of ground atoms,
$J$ is a Herbrand model of the facts $a \leftarrow$ ($a \in I$) if and only if $I \subseteq J$.

Source: derived here. -/
theorem isModel_factClauses_iff {I J : Set α} : IsModel (factClauses I) J ↔ I ⊆ J := by
  constructor
  · intro h a ha
    exact h ⟨a, []⟩ ⟨a, ha, rfl⟩ (by simp)
  · rintro h _ ⟨a, ha, rfl⟩ _
    exact h ha

/-- **Models of a union.** For sets $P, Q$ of ground definite clauses, a Herbrand interpretation
is a model of $P \cup Q$ if and only if it is a model of $P$ and of $Q$.

Source: derived here. -/
theorem isModel_union_iff {P Q : Set (DefiniteClause α)} {I : Set α} :
    IsModel (P ∪ Q) I ↔ IsModel P I ∧ IsModel Q I := by
  constructor
  · intro h
    exact ⟨fun c hc ↦ h c (Or.inl hc), fun c hc ↦ h c (Or.inr hc)⟩
  · rintro ⟨hP, hQ⟩ c (hc | hc)
    · exact hP c hc
    · exact hQ c hc

/-- **The least model is a model.** For a set $P$ of ground definite clauses, $M_P$ is a
Herbrand model of $P$. -/
private theorem isModel_leastModel (P : Set (DefiniteClause α)) : IsModel P (leastModel P) :=
  (leastModel_characterization P).2.1.1

/-- **The least model lies below every model.** For a set $P$ of ground definite clauses and a
Herbrand model $I$ of $P$, $M_P \subseteq I$. -/
private theorem leastModel_subset {P : Set (DefiniteClause α)} {I : Set α} (h : IsModel P I) :
    leastModel P ⊆ I :=
  (leastModel_characterization P).2.1.2 h

/-- **Two-stage computation of the least Herbrand model of a ground definite program.** Write
$M_P$ for the least Herbrand model of a set $P$ of ground definite clauses. Let $P_1$ and $P_2$ be
sets of ground definite clauses over a type $\alpha$ of ground atoms such that no head of a clause
of $P_2$ occurs in the body of a clause of $P_1$. Then the least Herbrand model of $P_1 \cup P_2$
is the least Herbrand model of the clauses of $P_2$ together with the facts $a \leftarrow$ for
$a \in M_{P_1}$:
$$M_{P_1 \cup P_2} = M_{P_2 \cup \{a \leftarrow \;:\; a \in M_{P_1}\}}.$$

Source: derived here, for the positive case of [S. Abiteboul, R. Hull and V. Vianu,
*Foundations of Databases*, Addison-Wesley, 1995 (Lemma 15.2.9, p. 382)][abiteboul1995foundations],
which is stated there for semipositive programs and a stratification, with the stratified
semantics defined on p. 381. -/
theorem leastModel_union_eq_twoStage {P₁ P₂ : Set (DefiniteClause α)}
    (h : ∀ c₂ ∈ P₂, ∀ c₁ ∈ P₁, c₂.head ∉ c₁.body) :
    leastModel (P₁ ∪ P₂) = leastModel (P₂ ∪ factClauses (leastModel P₁)) := by
  have hM := isModel_union_iff.mp (isModel_leastModel (P₁ ∪ P₂))
  have hM₁ : leastModel P₁ ⊆ leastModel (P₁ ∪ P₂) := leastModel_subset hM.1
  have hM' := isModel_union_iff.mp (isModel_leastModel (P₂ ∪ factClauses (leastModel P₁)))
  have hM₁' := isModel_factClauses_iff.mp hM'.2
  -- Every atom of the second-stage model is in `M₁` or is a head of a clause of `P₂`.
  have hsplit : leastModel (P₂ ∪ factClauses (leastModel P₁)) ⊆
      leastModel P₁ ∪ {a | ∃ c ∈ P₂, c.head = a} := by
    refine leastModel_subset (isModel_union_iff.mpr ⟨fun c hc _ ↦ Or.inr ⟨c, hc, rfl⟩, ?_⟩)
    exact isModel_factClauses_iff.mpr Set.subset_union_left
  refine subset_antisymm (leastModel_subset ?_)
    (leastModel_subset (isModel_union_iff.mpr ⟨hM.2, isModel_factClauses_iff.mpr hM₁⟩))
  refine isModel_union_iff.mpr ⟨fun c hc hb ↦ hM₁' ?_, hM'.1⟩
  refine isModel_leastModel P₁ c hc fun b hb' ↦ ?_
  rcases hsplit (hb b hb') with hb₁ | ⟨c₂, hc₂, rfl⟩
  · exact hb₁
  · exact absurd hb' (h c₂ hc₂ c hc)

end Cslib.LogicProgramming
