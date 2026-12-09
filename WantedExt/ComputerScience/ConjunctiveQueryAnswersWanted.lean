/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Databases.ConjunctiveQueryCores
public import CSLibExt.Databases.SafeConjunctiveQueries

@[expose] public section

namespace Cslib.Databases.ConjunctiveQueries.WithConstants

/-- The active domain of the whole database: values occurring in any database fact. -/
def databaseActiveDomain (D : DB) : Set ℕ :=
  {x | ∃ r : ℕ, ∃ row ∈ D r, x ∈ row}

/-- **Answers of a conjunctive query.** For an admissible query over a relational schema,
answers are precisely the head tuples of consistent assignments into the whole database's
active domain, equivalently of maps on its terms that fix constants and preserve body facts.
Every answer has the head's length and entries in that active domain.

Constants and variables use the disjoint constructors of `Term`, each indexed by `ℕ`.
`hQ` requires a nonempty, schema-typed body and a variable-only head whose variables occur in
the body. The query arity is `Q.head.length`; the existential assignment includes the body-only
variables. Repeated head variables retain their positions. For Boolean queries (`Q.head = []`),
truth means `[] ∈ answers D Q`, the instance `t = []` of the characterization below.
Assignments are restricted only on variables of the query; term maps are restricted only on
terms of the query. No finiteness assumption is made on the whole database's active domain.

Source: M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying
Data*, preliminary version of 19 August 2022, Definition 12.1 and the semantics following
Example 12.2 (pp. 93–94), and Theorem 13.2 (p. 102),
<https://github.com/pdm-book/community>. -/
public theorem_wanted mem_answers_iff_databaseActiveDomain
    (S : Schema) (Q : Query) (hQ : Q.Admissible S) (D : DB) (t : List ℕ) :
    (t ∈ answers D Q ↔
      ∃ σ : Assign, (∀ v ∈ Q.varOrder, σ v ∈ databaseActiveDomain D) ∧
        Satisfies D Q σ ∧ Q.head.map (Term.eval σ) = t) ∧
    (t ∈ answers D Q ↔
      ∃ h : Term → ℕ,
        (∀ u ∈ Q.head ++ Q.body.flatMap Prod.snd, h u ∈ databaseActiveDomain D) ∧
        (∀ c ∈ Q.consts, h (.const c) = c) ∧
        (∀ a ∈ Q.body, a.2.map h ∈ D a.1) ∧ Q.head.map h = t) ∧
    (t ∈ answers D Q →
      t.length = Q.head.length ∧ ∀ x ∈ t, x ∈ databaseActiveDomain D)

end Cslib.Databases.ConjunctiveQueries.WithConstants
