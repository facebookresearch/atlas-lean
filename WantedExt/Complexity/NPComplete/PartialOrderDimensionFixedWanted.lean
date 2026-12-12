/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# PARTIAL ORDER DIMENSION (fixed K >= 3) is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), open problem [OPEN7] PARTIAL
ORDER DIMENSION (the fixed-`K ≥ 3` case is listed as open);
M. Yannakakis, "The complexity of the partial order dimension problem", SIAM
Journal on Algebraic and Discrete Methods 3 (1982), 351-358,
doi:10.1137/0603036.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PartialOrderDimensionFixedDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PartialOrderDimensionFixed

/-!
# PARTIAL ORDER DIMENSION (fixed K >= 3) is NP-complete

For a fixed integer `K ≥ 3`: INSTANCE: a directed acyclic graph `G = (V, A)` that is
transitive, i.e., whenever `(u, v) ∈ A` and `(v, w) ∈ A`, then `(u, w) ∈ A`, with
`K ≤ |V|²`. QUESTION: does there exist a collection of `k ≤ K` linear orderings of `V` such
that `(u, v) ∈ A` if and only if `u` is less than `v` in each of the orderings?

This is PARTIAL ORDER DIMENSION (`MetaMathlibExt.Complexity.NPComplete.PartialOrderDimension`)
with the bound `K` fixed instead of part of the instance. The instance is the adjacency matrix
alone; the parent's instance is the pair of the matrix and the fixed `K`, and the parent's
well-formedness conditions (including Garey and Johnson's `K ≤ |V|²`) and question are reused
unchanged.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **PARTIAL ORDER DIMENSION (fixed K >= 3) belongs to NP.** For every fixed `K ≥ 3`, the question
is whether a partial order has dimension at most `K`. A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted partialOrderDimensionFixed_mem_NP (K : ℕ) (_hK : 3 ≤ K) :
    partialOrderDimensionFixedDec K ∈ Cslib.Complexity.NP

/-- **SAT reduces to PARTIAL ORDER DIMENSION (fixed $K \ge 3$).** For every fixed integer $K \ge 3$,
an instance is the order matrix of a partial order on $n$ elements with $K \le n^2$, and the
question is whether the order has dimension at most $K$; a bit string that does not encode such an
instance, for example an order with $n^2 < K$, is a no-instance. The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Yannakakis (1982), by a reduction from 3-colourability, as
recorded by Felsner, Mustaţă and Pergel (2017), §1; Garey and Johnson (1979), [OPEN7], for the
question. -/
public theorem_wanted satDec_polyManyOneRed_partialOrderDimensionFixed (K : ℕ) (_hK : 3 ≤ K) :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec (partialOrderDimensionFixedDec K)

end MetaMathlibExt.Complexity.NPComplete.PartialOrderDimensionFixed
