/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Databases.ConjunctiveQueriesConstants
public import Mathlib.ModelTheory.Semantics

@[expose] public section

/-!
# Boolean conjunctive queries are preserved under direct products

Fix a bijection `τ` between pairs of domain elements and domain elements. The *direct product*
`D ⊗ D'` of two databases holds, for each relation name `R`, exactly the facts
`R (τ (a₁, a'₁), …, τ (aₙ, a'ₙ))` with `R (a₁, …, aₙ)` a fact of `D` and `R (a'₁, …, a'ₙ)` a
fact of `D'`. Every Boolean conjunctive query without constants that holds in both databases
holds in their product.

## Conventions of this module

* Databases, conjunctive queries and their satisfaction are those of
  `CSLibExt.Databases.ConjunctiveQueries`: a database maps each relation name to a finite set of
  tuples of natural numbers. A query is Boolean when its head is the empty tuple, and it then
  holds exactly when `[] ∈ answers D Q`; since an answer has the head's length, `[]` can be an
  answer only of a query whose head is empty, so that membership already restricts the clauses
  below to Boolean queries and no separate hypothesis states it.
* That model types no arities, while the source's schema gives each relation name one. The
  product therefore pairs only tuples of equal length (`directProduct`); pairing tuples of
  different lengths through `List.zipWith` would truncate the longer one and invent facts that
  the source's product does not have. Over a schema every tuple of a relation has its arity, so
  the filter removes nothing there.
* The independence of the product from `τ` is stated twice, for the two readings the page gives:
  the two products are isomorphic as databases, through the bijection `τ' ∘ τ⁻¹` of the domain,
  and no first-order sentence separates them. For the second, a database is read as a structure
  over the language `dbLanguage`, whose relation symbols of each arity are the relation names and
  which has no function or constant symbols at all, so "without constants" is built into the
  language rather than imposed on the sentence.
* The page's last clause, that a query mentioning a constant can tell whether `τ (a, a) = a`, is
  stated as the existence of a database, two bijections and a Boolean query with constants, in
  the syntax of `CSLibExt.Databases.ConjunctiveQueriesConstants`, that holds in one product and
  fails in the other.

Nothing is asserted about products of more than two databases, about queries with a nonempty
head, or about the converse (preservation under products does not characterise conjunctive
queries here).

Source: M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying
Data*, preliminary version of 19 August 2022, open access at
<https://github.com/pdm-book/community>: the definition of the direct product of databases
(p. 105), Definition 13.8 and Proposition 13.9 (p. 106).
-/

namespace WantedExt.ComputerScience.Databases.DirectProductPreservationWanted

open Cslib.Databases.ConjunctiveQueries

/-- **The direct product of two databases** along a bijection `τ` between pairs of domain
elements and domain elements: for each relation name, the tuples `τ (a₁, a'₁), …, τ (aₙ, a'ₙ)`
obtained from a tuple of `D` and a tuple of `D'` of the same length.

Equal lengths are required because this model types no arities; over a schema, where every tuple
of a relation has that relation's arity, the condition holds of every pair.

Source: Arenas, Barceló, Libkin, Martens and Pieris, *Database Theory: Querying Data*, p. 105. -/
def directProduct (τ : ℕ × ℕ ≃ ℕ) (D D' : DB) : DB :=
  fun r => (((D r) ×ˢ (D' r)).filter fun p => p.1.length = p.2.length).image
    fun p => List.zipWith (fun a a' => τ (a, a')) p.1 p.2

/-- **An isomorphism of databases** along a bijection `f` of the domain: a tuple is a fact of `D`
exactly when its image is a fact of `D'`. -/
def IsIso (f : ℕ ≃ ℕ) (D D' : DB) : Prop :=
  ∀ (r : ℕ) (t : List ℕ), t ∈ D r ↔ t.map f ∈ D' r

/-- **The language of databases**: no function symbols, and for each arity the relation names.
It has no constant symbols, so its sentences are the Boolean first-order queries without
constants. -/
def dbLanguage : FirstOrder.Language :=
  ⟨fun _ => Empty, fun _ => ℕ⟩

/-- A database read as a structure on the domain `ℕ` over `dbLanguage`: the relation name `r` of
arity `n` holds of a tuple exactly when that tuple is a fact of `D`. -/
@[instance_reducible]
def dbStructure (D : DB) : dbLanguage.Structure ℕ where
  funMap := fun {n} f _ => by cases n <;> exact f.elim
  RelMap := fun {n} r x => List.ofFn x ∈ D r

/-- **Boolean conjunctive queries are preserved under direct products.**

For every bijection `τ`, every Boolean conjunctive query without constants that holds in both
`D` and `D'` holds in `directProduct τ D D'`; moreover the product does not depend on `τ` up to
isomorphism, and no first-order sentence over `dbLanguage`, a language without constants,
separates two products of the same pair of databases, while a Boolean query with constants can.

Source: Arenas, Barceló, Libkin, Martens and Pieris, *Database Theory: Querying Data*,
preliminary version of 19 August 2022, the direct product of databases (p. 105), Definition 13.8
and Proposition 13.9 (p. 106). -/
theorem_wanted boolean_conjunctiveQuery_preserved_under_directProduct :
    (∀ (τ : ℕ × ℕ ≃ ℕ) (D D' : DB) (Q : CQ),
      [] ∈ answers D Q → [] ∈ answers D' Q → [] ∈ answers (directProduct τ D D') Q) ∧
    (∀ (τ τ' : ℕ × ℕ ≃ ℕ) (D D' : DB),
      IsIso ((τ.symm.trans τ' : ℕ ≃ ℕ)) (directProduct τ D D') (directProduct τ' D D')) ∧
    (∀ (f : ℕ ≃ ℕ) (D₁ D₂ : DB) (Q : CQ), IsIso f D₁ D₂ →
      ([] ∈ answers D₁ Q ↔ [] ∈ answers D₂ Q)) ∧
    (∀ (τ τ' : ℕ × ℕ ≃ ℕ) (D D' : DB) (φ : dbLanguage.Sentence),
      @FirstOrder.Language.Sentence.Realize dbLanguage ℕ
          (dbStructure (directProduct τ D D')) φ ↔
        @FirstOrder.Language.Sentence.Realize dbLanguage ℕ
          (dbStructure (directProduct τ' D D')) φ) ∧
    (∃ (τ τ' : ℕ × ℕ ≃ ℕ) (D : DB) (Q : WithConstants.Query),
      [] ∈ WithConstants.answers (directProduct τ D D) Q ∧
      [] ∉ WithConstants.answers (directProduct τ' D D) Q)

end WantedExt.ComputerScience.Databases.DirectProductPreservationWanted
