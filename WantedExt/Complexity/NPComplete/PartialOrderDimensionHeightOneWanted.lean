/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# PARTIAL ORDER DIMENSION for height-one orders (fixed K >= 4) is NP-complete

Source:
M. Yannakakis, "The complexity of the partial order dimension problem", SIAM Journal on
Algebraic and Discrete Methods 3(3) (1982), 351-358, doi:10.1137/0603036;
S. Felsner, I. Mustaţă and M. Pergel, "The complexity of the partial order dimension problem:
closing the gap", SIAM Journal on Discrete Mathematics 31(1) (2017), 172-189,
doi:10.1137/15M1007720 (records the attribution: "Yannakakis also showed that for `k ≥ 4` to
test if a partial order of height 2 has dimension `≤ k` is NP-complete"; their "height 2" counts
the elements of a longest chain, so it is "height one" here);
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), open problem [OPEN7] PARTIAL ORDER DIMENSION (parent
problem).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PartialOrderDimensionHeightOneDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PartialOrderDimensionHeightOne

/-!
# PARTIAL ORDER DIMENSION for height-one orders (fixed K >= 4) is NP-complete

For a fixed integer `K ≥ 4`: INSTANCE: a partial order `(V, <)` of height one, i.e. with no
chain of more than two elements (every element is minimal or maximal), given as a directed
acyclic transitive graph `G = (V, A)` with `(u, v) ∈ A` iff `u < v`, with `K ≤ |V|²`.
QUESTION: is the dimension of `(V, <)` at most `K`, i.e. is there a collection of `k ≤ K` linear
orderings of `V` such that `(u, v) ∈ A` if and only if `u` is less than `v` in each of them?

This is PARTIAL ORDER DIMENSION with the bound fixed
(`WantedExt.Complexity.NPComplete.PartialOrderDimensionFixedWanted`) restricted to orders of
height one: the instance (an adjacency matrix), the parent's well-formedness (square matrix,
acyclic, transitive, `0 < K ≤ |V|²`) and the question are reused unchanged, and the restriction
is added to well-formedness: no arcs `(u, v)` and `(v, w)` both exist, so no chain has three
elements. Garey and Johnson's `K ≤ |V|²` (inherited) only excludes orders with fewer than
`√K` elements, which have dimension at most `K` anyway.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **PARTIAL ORDER DIMENSION for height-one orders (fixed K >= 4) belongs to NP.** For every fixed
`K ≥ 4`, the question is whether a partial order of height one has dimension at most `K`. A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem_wanted partialOrderDimensionHeightOne_mem_NP (K : ℕ) (_hK : 4 ≤ K) :
    partialOrderDimensionHeightOneDec K ∈ Cslib.Complexity.NP

/-- **SAT reduces to PARTIAL ORDER DIMENSION for height-one orders (fixed $K \ge 4$).** For every
fixed integer $K \ge 4$, an instance is the order matrix of a partial order on $n$ elements with
$K \le n^2$ and no chain of three elements (height at most one, counting arcs; orders with no arc
are allowed), and the question is whether the order has dimension at most $K$; a bit string that
does not encode such an instance, for example an order with $n^2 < K$, is a no-instance. The
reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Yannakakis (1982), as recorded by Felsner, Mustaţă and Pergel
(2017), abstract and §1 (their height 2 counts the elements of a longest chain). -/
public theorem_wanted satDec_polyManyOneRed_partialOrderDimensionHeightOne (K : ℕ) (_hK : 4 ≤ K) :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec (partialOrderDimensionHeightOneDec K)

end MetaMathlibExt.Complexity.NPComplete.PartialOrderDimensionHeightOne
