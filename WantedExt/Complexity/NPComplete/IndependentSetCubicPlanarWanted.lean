/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# INDEPENDENT SET on cubic planar graphs is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT20] INDEPENDENT SET, comment:
"Remains NP-complete for cubic planar graphs [Garey, Johnson, and Stockmeyer, 1976], [Garey and
Johnson, 1977a], [Maier and Storer, 1977]";
B. Mohar, "Face covers and the genus problem for apex graphs", Journal of Combinatorial Theory,
Series B 82(1) (2001), 102-117, doi:10.1006/jctb.2000.2026, Theorem 4.1(a).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.IndependentSetCubicPlanarDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.IndependentSetCubicPlanar

/-!
# INDEPENDENT SET on cubic planar graphs is NP-complete

INSTANCE: a cubic planar graph `G = (V, E)`, and a positive integer `K ≤ |V|`.
QUESTION: does `G` contain an independent set of size `K` or more, that is, a subset `V' ⊆ V`
with `|V'| ≥ K` such that no two vertices of `V'` are joined by an edge in `E`?

This is INDEPENDENT SET ([GT20]) restricted to cubic planar graphs, as in the [GT20] comment.
Cubic is Mathlib's `SimpleGraph.IsRegularOfDegree 3` (every vertex has degree exactly 3), and
planar is MathlibExt's `SimpleGraph.IsPlanar` (a crossing-free straight-line drawing, which by
Fáry's theorem exists exactly for the planar graphs).

Hardness: Mohar, Theorem 4.1(a): "The minimum vertex cover and the maximum independent set
problem are NP-hard also when restricted to 2-connected cubic planar graphs". Every 2-connected
cubic planar graph is a cubic planar graph, so his reduction is also a reduction to this problem
(the 2-connected restriction is `IndependentSetTwoConnectedCubicPlanarWanted`). Membership in
NP: the certificate is `V'`; cubicity is checked in polynomial time, and planarity in linear time
(Hopcroft and Tarjan, "Efficient planarity testing", Journal of the ACM 21 (1974), 549-568).

The instance, the graph and the question follow
`WantedExt.Complexity.NPComplete.TriangleFreeIndependentSetWanted`: a vertex count `n`
(vertices `Fin n`), an edge list and the bound `K`; the independent set is a `Finset` whose
coercion is Mathlib's `SimpleGraph.IsIndepSet`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

NP-completeness is split into the two statements that `WantedExt/README.md` ("Splitting an
NP-completeness proof") describes: membership of `independentSetCubicPlanarDec` in
`Cslib.Complexity.NP`, and a polynomial-time many-one reduction (`Cslib.Complexity.PolyManyOneRed`)
to `independentSetCubicPlanarDec` from SAT (`Cslib.CookLevin.satDec`), which is already proved
NP-complete. `Cslib.Complexity.NPHard.of_polyManyOneRed` with the proved hardness of SAT turns the
reduction into NP-hardness, and `Cslib.Complexity.NPComplete.mk` combines it with membership into
NP-completeness.
-/

/-- **INDEPENDENT SET on cubic planar graphs belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem_wanted independentSetCubicPlanar_mem_NP :
    independentSetCubicPlanarDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to INDEPENDENT SET on cubic planar graphs.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT20], comment; Mohar (2001),
Theorem 4.1(a). -/
public theorem_wanted satDec_polyManyOneRed_independentSetCubicPlanar :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec independentSetCubicPlanarDec

end MetaMathlibExt.Complexity.NPComplete.IndependentSetCubicPlanar
