/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Databases.ConjunctiveQueries
public import Mathlib.Data.ENat.Lattice
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity

/-!
# Endogenous facts and the resilience of a query

A database `D` (`Cslib.Databases.ConjunctiveQueries.DB`) is split into the facts of the relations
marked endogenous, `D_n`, which may be deleted, and the other, exogenous, facts `D_x`, which are
taken as given. For a Boolean query `q`, given as the property of databases on which it is true,
`(D, k) ∈ RES(q)` when `D ⊨ q` and deleting some set of at most `k` endogenous facts makes `q`
false; such a set is a contingency set. The resilience of `q` on `D` is the least such `k`, and `⊤`
when there is none.

For a Boolean query decidable in polynomial time, with finitely many relation names marked
endogenous, `RES(q)` is in NP (`resDec_mem_NP`). Databases are given to Turing machines as lists of
facts, with the repository's canonical bitstring encoding.

## References

* [C. Freire, W. Gatterbauer, N. Immerman and A. Meliou, *A Characterization of the Complexity of
  Resilience and Responsibility for Self-join-free Conjunctive Queries*
  (§2, §2.1, Definition 2.1)][freire2015characterization]
-/

@[expose] public section

namespace Cslib.Databases.Resilience

open Cslib.Databases.ConjunctiveQueries

/-- A fact of a database: a relation name together with a tuple of values.

Source: [C. Freire, W. Gatterbauer, N. Immerman and A. Meliou, *A Characterization of the
Complexity of Resilience and Responsibility for Self-join-free Conjunctive Queries*
(§2)][freire2015characterization]. -/
abbrev Fact := ℕ × List ℕ

/-- The endogenous facts `D_n` of a database `D`, for the set `endo` of relation names marked
endogenous: the facts `(r, t)` with `t` a tuple of the relation `r` of `D` and `r ∈ endo`. The
other facts of `D` are its exogenous facts `D_x`, so that `D = D_x ∪ D_n`.

Source: [C. Freire, W. Gatterbauer, N. Immerman and A. Meliou, *A Characterization of the
Complexity of Resilience and Responsibility for Self-join-free Conjunctive Queries*
(§2)][freire2015characterization]. -/
def endogenousFacts (endo : Set ℕ) (D : DB) : Set Fact :=
  {f | f.1 ∈ endo ∧ f.2 ∈ D f.1}

/-- The database `D ∖ Γ`: the database `D` with the facts of the finite set `Γ` deleted.

Source: [C. Freire, W. Gatterbauer, N. Immerman and A. Meliou, *A Characterization of the
Complexity of Resilience and Responsibility for Self-join-free Conjunctive Queries*
(§2.1, Definition 2.1)][freire2015characterization]. -/
def deleteFacts (D : DB) (Γ : Finset Fact) : DB :=
  fun r => (D r).filter fun t => (r, t) ∉ Γ

/-- A contingency set of a Boolean query `q`, given as the property of databases on which it is
true, on a database `D` with the relation names in `endo` marked endogenous: `q` is true on `D`,
and `Γ` is a finite set of endogenous facts of `D` whose deletion from `D` makes `q` false.

Source: [C. Freire, W. Gatterbauer, N. Immerman and A. Meliou, *A Characterization of the
Complexity of Resilience and Responsibility for Self-join-free Conjunctive Queries*
(§2.1, Definition 2.1)][freire2015characterization]. -/
def IsContingencySet (q : DB → Prop) (endo : Set ℕ) (D : DB) (Γ : Finset Fact) : Prop :=
  q D ∧ ↑Γ ⊆ endogenousFacts endo D ∧ ¬ q (deleteFacts D Γ)

/-- The resilience problem `RES(q)` of a Boolean query `q`, given as the property of databases on
which it is true, with the relation names in `endo` marked endogenous: the pairs `(D, k)` such
that `q` has a contingency set on `D` of at most `k` facts, that is, `q` is true on `D` and some
finite set of at most `k` endogenous facts of `D` has deletion from `D` making `q` false.

Source: [C. Freire, W. Gatterbauer, N. Immerman and A. Meliou, *A Characterization of the
Complexity of Resilience and Responsibility for Self-join-free Conjunctive Queries*
(§2.1, Definition 2.1)][freire2015characterization]. -/
def RES (q : DB → Prop) (endo : Set ℕ) : Set (DB × ℕ) :=
  {p | ∃ Γ : Finset Fact, IsContingencySet q endo p.1 Γ ∧ Γ.card ≤ p.2}

/-- The resilience of a Boolean query `q`, given as the property of databases on which it is true,
on a database `D` with the relation names in `endo` marked endogenous: the least number `k` of
endogenous facts of `D` whose deletion makes `q` false, when `q` is true on `D` (that is, the
least `k` with `(D, k) ∈ RES(q)`), and `⊤` when no such `k` exists. The value `⊤` is the page's
convention for the case the source leaves undefined.

Source: [C. Freire, W. Gatterbauer, N. Immerman and A. Meliou, *A Characterization of the
Complexity of Resilience and Responsibility for Self-join-free Conjunctive Queries*
(§2.1)][freire2015characterization]. -/
noncomputable def resilience (q : DB → Prop) (endo : Set ℕ) (D : DB) : ℕ∞ :=
  ⨅ (k : ℕ) (_ : (D, k) ∈ RES q endo), (k : ℕ∞)

/-- The database whose facts are those listed in `fs`.

Source: introduced here, to state the observation of [C. Freire, W. Gatterbauer, N. Immerman and
A. Meliou, *A Characterization of the Complexity of Resilience and Responsibility for Self-join-free
Conjunctive Queries* (§2.1)][freire2015characterization]. -/
def ofFacts (fs : List Fact) : DB :=
  fun r => ((fs.filter fun f => f.1 = r).map Prod.snd).toFinset

open Classical in
/-- A Boolean query `q`, given as the property of databases on which it is true, as a decision
problem over bitstrings: a bitstring that decodes, in the canonical bitstring encoding, to a list
of facts is accepted when `q` is true on the database with those facts, and every other bitstring
is rejected.

Source: introduced here, to state the observation of [C. Freire, W. Gatterbauer, N. Immerman and
A. Meliou, *A Characterization of the Complexity of Resilience and Responsibility for Self-join-free
Conjunctive Queries* (§2.1)][freire2015characterization]. -/
noncomputable def queryDec (q : DB → Prop) : MetaMathlibExt.ComplexityTheory.DecisionProblem :=
  fun x =>
    match MetaMathlibExt.BitstringEncoding.bitDecode (α := List Fact) x with
    | some fs => decide (q (ofFacts fs))
    | none => false

open Classical in
/-- The resilience problem `RES(q)` of a Boolean query `q` with the relation names in `endo` marked
endogenous, as a decision problem over bitstrings: a bitstring that decodes, in the canonical
bitstring encoding, to a list of facts `fs` and a number `k` is accepted when the pair of the
database with the facts `fs` and `k` belongs to `RES(q)`, and every other bitstring is rejected.

Source: introduced here, to state the observation of [C. Freire, W. Gatterbauer, N. Immerman and
A. Meliou, *A Characterization of the Complexity of Resilience and Responsibility for Self-join-free
Conjunctive Queries* (§2.1)][freire2015characterization]. -/
noncomputable def resDec (q : DB → Prop) (endo : Set ℕ) :
    MetaMathlibExt.ComplexityTheory.DecisionProblem :=
  fun x =>
    match MetaMathlibExt.BitstringEncoding.bitDecode (α := List Fact × ℕ) x with
    | some i => decide ((ofFacts i.1, i.2) ∈ RES q endo)
    | none => false

/-- **The resilience problem is in NP for queries decidable in polynomial time.** Let `q` be a
Boolean query, given as the property of databases on which it is true, that is decidable in
polynomial time on databases given as lists of facts, and mark the relation names of a finite set
`endo` endogenous. Then the resilience problem `RES(q)`, on instances given as a list of facts and
a number `k`, is in NP. The source observes this without proof, for self-join-free Boolean
conjunctive queries.

Source: [C. Freire, W. Gatterbauer, N. Immerman and A. Meliou, *A Characterization of the
Complexity of Resilience and Responsibility for Self-join-free Conjunctive Queries*
(§2.1)][freire2015characterization]. -/
public theorem_wanted resDec_mem_NP (q : DB → Prop) (endo : Finset ℕ)
    (hq : queryDec q ∈ Cslib.Complexity.P) :
    resDec q ↑endo ∈ Cslib.Complexity.NP

end Cslib.Databases.Resilience
