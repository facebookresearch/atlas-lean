/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.ConjunctiveQueryCores

/-!
# Determinacy of a query by views

This file defines finite and unrestricted determinacy of a conjunctive query with constants
by a finite set of views, over the conjunctive queries with constants of
`CSLibExt.Databases.ConjunctiveQueriesConstants`. Finite determinacy quantifies over databases
(`DB`), unrestricted determinacy over possibly infinite structures on the domain `ℕ`
(`Structure`), with constants as standard names in both.

Source: T. Gogacz and J. Marcinkowski, "Red Spider Meets a Rainworm: Conjunctive Query Finite
Determinacy Is Undecidable", PODS 2016, pp. 121–134, https://doi.org/10.1145/2902251.2902288;
Sections I and II of arXiv:1512.01681v1, https://arxiv.org/abs/1512.01681v1.
-/

@[expose] public section

namespace Cslib.Databases.ConjunctiveQueries.WithConstants

/-- **Structures on the domain `ℕ`.** A structure assigns to each relation name `r : ℕ` a
possibly infinite set of `ℕ`-tuples: `Structure = ℕ → Set (List ℕ)`. Every constant `c` is
the domain element `c`, since `Term.eval` is the identity on constants. -/
abbrev Structure := ℕ → Set (List ℕ)

/-- **Satisfaction of a query body in a structure.** `StructSatisfies M Q σ` holds exactly when
`∀ a ∈ Q.body, a.2.map (Term.eval σ) ∈ M a.1`. Assignments range over all of `ℕ` and fix
constants, as in `Satisfies`. -/
def StructSatisfies (M : Structure) (Q : Query) (σ : Assign) : Prop :=
  ∀ a ∈ Q.body, a.2.map (Term.eval σ) ∈ M a.1

/-- **Answers of a query in a structure.** `structAnswers M Q` is the set of evaluated head
tuples `Q.head.map (Term.eval σ)` of the assignments `σ` with `StructSatisfies M Q σ`. -/
def structAnswers (M : Structure) (Q : Query) : Set (List ℕ) :=
  {t | ∃ σ : Assign, StructSatisfies M Q σ ∧ Q.head.map (Term.eval σ) = t}

/-- **Finite determinacy of a query by views.** A finite set `Qs` of conjunctive queries with
constants (the views) finitely determines the query `Q0`, all admissible over the schema `S`,
when any two databases giving the same answer on every view give the same answer on `Q0`:
`∀ D1 D2 : DB, (∀ Q ∈ Qs, answers D1 Q.val = answers D2 Q.val) →
answers D1 Q0.val = answers D2 Q0.val`.

A `DB` assigns a finite set of `ℕ`-tuples to each relation name. Admissibility over `S`
(`Query.Admissible`) types every body atom by the finite schema and makes every head variable
occur in the body, so only the relations of `S` affect the answers, which are finite. The
conjunctive query finite determinacy problem asks, given `Qs` and `Q0`, whether
`FinitelyDetermines S Qs Q0` holds. -/
def FinitelyDetermines (S : Schema) (Qs : Finset {Q : Query // Q.Admissible S})
    (Q0 : {Q : Query // Q.Admissible S}) : Prop :=
  ∀ D1 D2 : DB,
    (∀ Q ∈ Qs, answers D1 Q.val = answers D2 Q.val) →
      answers D1 Q0.val = answers D2 Q0.val

/-- **Unrestricted determinacy of a query by views.** The views `Qs` determine `Q0`, all
admissible over the schema `S`, when any two structures on the domain `ℕ` giving the same
answer on every view give the same answer on `Q0`:
`∀ M1 M2 : Structure, (∀ Q ∈ Qs, structAnswers M1 Q.val = structAnswers M2 Q.val) →
structAnswers M1 Q0.val = structAnswers M2 Q0.val`.

Structures here have the domain `ℕ`, with constants as standard names. For conjunctive
queries this gives the same notion as structures with arbitrary domains, by downward
Löwenheim–Skolem with the constants fixed. -/
def Determines (S : Schema) (Qs : Finset {Q : Query // Q.Admissible S})
    (Q0 : {Q : Query // Q.Admissible S}) : Prop :=
  ∀ M1 M2 : Structure,
    (∀ Q ∈ Qs, structAnswers M1 Q.val = structAnswers M2 Q.val) →
      structAnswers M1 Q0.val = structAnswers M2 Q0.val

end Cslib.Databases.ConjunctiveQueries.WithConstants
