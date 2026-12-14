/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# VERTEX COVER on planar graphs of maximum degree 3 is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [GT1] VERTEX COVER, p. 190, comment
("Equivalent complexity to INDEPENDENT SET with respect to restrictions on G"), and problem
[GT20] INDEPENDENT SET, p. 195, comment ("Remains NP-complete for cubic planar graphs [Garey,
Johnson, and Stockmeyer, 1976], [Garey and Johnson, 1977a], [Maier and Storer, 1977]");
M. R. Garey, D. S. Johnson and L. Stockmeyer, "Some simplified NP-complete graph problems",
Theoretical Computer Science 1(3) (1976), 237-267, doi:10.1016/0304-3975(76)90059-1;
M. R. Garey and D. S. Johnson, "The rectilinear Steiner tree problem is NP-complete", SIAM
Journal on Applied Mathematics 32(4) (1977), 826-834, doi:10.1137/0132071;
B. Mohar, "Face covers and the genus problem for apex graphs", Journal of Combinatorial Theory,
Series B 82(1) (2001), 102-117, doi:10.1006/jctb.2000.2026, Theorem 4.1(a).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Karp.Clique
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.VertexCoverPlanarMaxDegreeThreeDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.VertexCoverPlanarMaxDegreeThree

/-!
# VERTEX COVER on planar graphs of maximum degree 3 is NP-complete

INSTANCE: a planar graph `G = (V, E)` with no vertex degree exceeding `3`, and a positive integer
`K ≤ |V|`.
QUESTION: is there a vertex cover of size `K` or less for `G`, i.e., a subset `V' ⊆ V` with
`|V'| ≤ K` such that for each edge `{u, v} ∈ E` at least one of `u` and `v` belongs to `V'`?

The vertex cover is Mathlib's `SimpleGraph.IsVertexCover` of a `Finset` coerced to a set;
planarity is the repository's `SimpleGraph.IsPlanar` (a crossing-free straight-line drawing,
which by Fáry's theorem exists exactly for planar graphs) and the degree bound uses Mathlib's
`SimpleGraph.degree`. The graph is given, as in the sibling modules, by a vertex count `n`
(vertices `Fin n`) and a simple edge list.

Membership in NP: the certificate is `V'`; degrees are checked directly and planarity in linear
time (Hopcroft and Tarjan, J. ACM 21 (1974), 549-568). Hardness: `V'` is a vertex cover exactly
when `V - V'` is an independent set, so `(G, K) ↦ (G, |V| - K)` exchanges the two problems on
the same graph ([GT1], comment), and INDEPENDENT SET is NP-complete on cubic planar graphs
([GT20], comment; Mohar, Theorem 4.1(a): "The minimum vertex cover and the maximum independent
set problem are NP-hard also when restricted to 2-connected cubic planar graphs"). Cubic planar
graphs have maximum degree `3`, so those reductions land in this class.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from VERTEX COVER (`Cslib.Complexity.Karp.vertexCoverDec`).
-/

/-- **VERTEX COVER on planar graphs of maximum degree 3 belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem_wanted vertexCoverPlanarMaxDegreeThree_mem_NP :
    vertexCoverPlanarMaxDegreeThreeDec ∈ Cslib.Complexity.NP

/-- **VERTEX COVER reduces to VERTEX COVER on planar graphs of maximum degree 3.** The reduction
is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT1] and [GT20], comments;
Garey, Johnson and Stockmeyer (1976); Mohar (2001), Theorem 4.1(a). -/
public theorem_wanted vertexCoverDec_polyManyOneRed_vertexCoverPlanarMaxDegreeThree :
    Cslib.Complexity.PolyManyOneRed
      Cslib.Complexity.Karp.vertexCoverDec vertexCoverPlanarMaxDegreeThreeDec

end MetaMathlibExt.Complexity.NPComplete.VertexCoverPlanarMaxDegreeThree
