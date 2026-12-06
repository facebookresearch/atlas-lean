/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Databases.PositivePartitionedCNF
public import CSLibExt.Computability.Complexity.Classes

/-!
# Counting satisfying assignments of positive partitioned 2-CNF formulas

Theorem 5.1 of N. Dalvi and D. Suciu, *The dichotomy of probabilistic inference for unions of
conjunctive queries*, J. ACM 59(6), Article 30, 2012, gives the hardness of this counting
problem, crediting the bipartite vertex-cover result of J. S. Provan and M. O. Ball (1983).
Membership in #P counts assignments that choose an endpoint of each edge. The graph encoding
lists every row and the right-part size explicitly, so the assignment length is polynomially
bounded even for an edgeless graph with isolated vertices.
-/

@[expose] public section

namespace Cslib.Databases.PositivePartitionedCNF

/-- **Counting positive partitioned 2-CNF is #P-complete.** Counting assignments to the two
labeled parts satisfying all positive edge clauses is in #P, and every #P function is
computable in polynomial time with an oracle for this count. Dalvi and Suciu, Theorem 5.1
(pp. 33–34), take as input a positive partitioned 2-CNF formula and state that "#PP2CNF is hard
for #P." Here the count is extended to all bitstrings by returning zero on malformed encodings. -/
public theorem_wanted countEncoded_sharpPComplete :
    Cslib.Complexity.Classes.SharpPComplete countEncoded

end Cslib.Databases.PositivePartitionedCNF
