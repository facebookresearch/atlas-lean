/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# TOTAL COLORING is NP-complete

Source:
A. Sánchez-Arroyo, "Determining the total colouring number is NP-hard", Discrete Mathematics
78 (1989), 315-319, doi:10.1016/0012-365X(89)90187-8;
C. J. H. McDiarmid and A. Sánchez-Arroyo, "Total colouring regular bipartite graphs is
NP-hard", Discrete Mathematics 124 (1994), 155-162, doi:10.1016/0012-365X(92)00058-Y.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TotalColoringDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TotalColoring

/-!
# TOTAL COLORING is NP-complete

INSTANCE: a finite simple undirected graph `G = (V, E)` and a positive integer `K`.
QUESTION: is there a total coloring of `G` with at most `K` colors, that is, a map
`V ∪ E → {1, …, K}` that gives distinct colors to adjacent vertices, to edges sharing an
endpoint, and to each edge and each of its endpoints? Equivalently, is the total chromatic
number `χ''(G)` at most `K`?

Sánchez-Arroyo proves that deciding whether `χ''(G) = Δ(G) + 1` is NP-complete, by a reduction
from edge coloring; McDiarmid and Sánchez-Arroyo prove it for regular bipartite graphs. Since
`χ''(G) ≥ Δ(G) + 1` always, these are the instances of the problem stated here with
`K = Δ(G) + 1`; membership in NP is immediate (a coloring is a certificate).

A total coloring with colors `Fin K` is a pair of Mathlib colorings: a proper vertex coloring
`(Graph i).Coloring (Fin K)` (adjacent vertices get distinct colors) and a proper coloring of
the line graph `(Graph i).lineGraph.Coloring (Fin K)` (its vertices are the edges of the graph,
adjacent when they share an endpoint), such that no edge has the color of one of its endpoints.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **TOTAL COLORING belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem_wanted totalColoring_mem_NP :
    totalColoringDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to TOTAL COLORING.** The reduction is polynomial-time and preserves the decision
on every bit string.

For the underlying NP-hardness result: Sánchez-Arroyo (1989); McDiarmid and Sánchez-Arroyo (1994).
-/
public theorem_wanted satDec_polyManyOneRed_totalColoring :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec totalColoringDec

end MetaMathlibExt.Complexity.NPComplete.TotalColoring
