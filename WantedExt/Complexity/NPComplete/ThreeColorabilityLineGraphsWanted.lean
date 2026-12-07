/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# 3-COLORABILITY OF LINE GRAPHS is NP-complete

Source:
I. Holyer, "The NP-completeness of edge-coloring", SIAM Journal on Computing 10(4) (1981),
718-720, doi:10.1137/0210055 (deciding whether a cubic graph has chromatic index 3 is
NP-complete; a proper 3-edge-coloring of `H` is a proper 3-coloring of its line graph);
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT4] GRAPH K-COLORABILITY (the parent
problem), and [OPEN5] CHROMATIC INDEX;
ISGCI, *Information System on Graph Classes and their Inclusions*, class "line" (gc_249),
problem 3-Colourability: NP-complete, with the reference to Holyer (1981).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ThreeColorabilityLineGraphsDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityLineGraphs

open GraphColoring (GraphColoringInstance Graph GraphColoringFeasible)

/-!
# 3-COLORABILITY OF LINE GRAPHS is NP-complete

INSTANCE: a finite simple undirected graph `G = (V, E)` that is a line graph. QUESTION: is `G`
properly 3-colorable, i.e., is there a map `c : V → {1, 2, 3}` with `c(u) ≠ c(v)` for every edge
`uv`?

This is GRAPH COLORING (`GraphColoringWanted`, [GT4]) with the bound fixed to `K = 3`, restricted
to line graphs. A line graph is a graph isomorphic to the line graph `L(H)` of some finite simple
graph `H`: the vertices of `L(H)` are the edges of `H`, two of them adjacent when they share an
endpoint. This is the shared MathlibExt predicate `MetaMathlibExt.SimpleGraph.IsLineGraph`, over
Mathlib's `SimpleGraph.lineGraph` and graph isomorphisms `≃g`. Holyer proves that deciding
whether a cubic graph `H` has a proper 3-edge-coloring is NP-complete; the proper 3-edge-colorings
of `H` are exactly the proper 3-colorings of `L(H)`, which is computed from `H` in polynomial time,
so 3-colorability is NP-hard already on line graphs of cubic graphs. Membership in NP holds for
all graphs.

The instance type is a vertex count and an edge list; `withThreeColors` pairs it with the bound
`3` to reuse GRAPH COLORING's graph (`Graph`, a simple graph on `Fin n`), well-formedness
(simple edge list) and question (`Colorable 3`), as in `ThreeColorabilityDiameterThreeWanted`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **3-COLORABILITY OF LINE GRAPHS belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted threeColorabilityLineGraphs_mem_NP :
    threeColorabilityLineGraphsDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to 3-COLORABILITY OF LINE GRAPHS.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Holyer (1981); Garey and Johnson (1979), [GT4] (parent
problem); ISGCI, class "line". -/
public theorem_wanted satDec_polyManyOneRed_threeColorabilityLineGraphs :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec threeColorabilityLineGraphsDec

end MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityLineGraphs
