/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# CONJUNCTIVE BOOLEAN QUERY is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [SR31] CONJUNCTIVE BOOLEAN QUERY,
p. 233 (reference [Chandra and Merlin, 1977]; transformation from CLIQUE);
A. K. Chandra and P. M. Merlin, "Optimal implementation of conjunctive queries in relational
data bases", Proceedings of the 9th Annual ACM Symposium on Theory of Computing (STOC 1977),
77-90, doi:10.1145/800105.803397.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryDefs
public import CSLibExt.Computability.Complexity.Karp.Clique

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ConjunctiveBooleanQuery

/-!
# CONJUNCTIVE BOOLEAN QUERY is NP-complete

INSTANCE: a finite domain set `D`, a collection `R = {R₁, R₂, …, Rₘ}` of relations, where each
`Rᵢ` consists of a set of `dᵢ`-tuples with entries from `D`, and a conjunctive Boolean query
`Q` over `R` and `D`, where such a query `Q` is of the form
`(∃ y₁, y₂, …, y_l)(A₁ ∧ A₂ ∧ ⋯ ∧ A_r)` with each `Aᵢ` of the form `Rⱼ(u₁, u₂, …, u_{dⱼ})`
where each `u ∈ {y₁, y₂, …, y_l} ∪ D`.
QUESTION: is `Q`, when interpreted as a statement about `R` and `D`, true?

The domain is `D = {0, …, |D| - 1}`. A relation is its arity `d` and the list of its tuples
(lists of length `d`). The query is the number `l` of variables and the list of its atoms
`(j, [u₁, …, u_d])`, read `Rⱼ(u₁, …, u_d)` with relations indexed from `0`; a term `(true, v)`
is the variable `y_v` (indexed from `0`) and `(false, c)` is the domain element `c`. `Q` is true
iff some assignment of domain elements to the variables puts the tuple of every atom into its
relation.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from CLIQUE (`Cslib.Complexity.Karp.cliqueDec`).
-/

/-- **CONJUNCTIVE BOOLEAN QUERY belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted conjunctiveBooleanQuery_mem_NP :
    conjunctiveBooleanQueryDec ∈ Cslib.Complexity.NP

/-- **CLIQUE reduces to CONJUNCTIVE BOOLEAN QUERY.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SR31]; Chandra and Merlin
(1977). -/
public theorem_wanted cliqueDec_polyManyOneRed_conjunctiveBooleanQuery :
    Cslib.Complexity.PolyManyOneRed
      Cslib.Complexity.Karp.cliqueDec conjunctiveBooleanQueryDec

end MetaMathlibExt.Complexity.NPComplete.ConjunctiveBooleanQuery
