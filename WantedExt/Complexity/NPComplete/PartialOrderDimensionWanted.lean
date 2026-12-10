/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# PARTIAL ORDER DIMENSION is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), open problem [OPEN7] PARTIAL ORDER
DIMENSION;
M. Yannakakis, "The complexity of the partial order dimension problem", SIAM Journal on
Algebraic and Discrete Methods 3(3) (1982), 351-358, doi:10.1137/0603036.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PartialOrderDimensionDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PartialOrderDimension

/-!
# PARTIAL ORDER DIMENSION is NP-complete

An instance is a directed acyclic graph `G = (V, A)` that is transitive (whenever `(u, v)` and
`(v, w)` are arcs, so is `(u, w)`), and a positive integer `K ≤ |V|²`. The question is whether
there is a collection of `k ≤ K` linear orderings of `V` such that `(u, v)` is an arc if and
only if `u` precedes `v` in each of the orderings, i.e. whether the partial order `A` has
dimension at most `K`. Garey and Johnson list this as open problem [OPEN7]; Yannakakis (1982)
proved it NP-complete already for `K = 3`.

The digraph is given by its `n × n` adjacency matrix, so the encoding has at least `n²` bits
and a realizer of `k ≤ K ≤ n²` orderings is a certificate of polynomial size. (An arc list
with a binary vertex count would let `O(log n)` bits describe `n` isolated vertices.) A linear
ordering of `V = Fin n` is a permutation `σ` giving each vertex its position: `u` precedes `v`
in `σ` when `σ u < σ v`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **PARTIAL ORDER DIMENSION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted partialOrderDimension_mem_NP :
    partialOrderDimensionDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to PARTIAL ORDER DIMENSION.** The reduction is polynomial-time and preserves the
decision on every bit string.

Garey and Johnson (1979), [OPEN7], for the question; Yannakakis (1982) for hardness already when the
dimension bound $K$ equals $3$, as recorded by Felsner, Mustaţă and Pergel (2017), §1. -/
public theorem_wanted satDec_polyManyOneRed_partialOrderDimension :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec partialOrderDimensionDec

end MetaMathlibExt.Complexity.NPComplete.PartialOrderDimension
