/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# HAMILTONIAN PATH IN LINE GRAPHS is NP-complete

Source:
A. A. Bertossi, "The edge Hamiltonian path problem is NP-complete", Information Processing
Letters 13 (1981), 157-159, doi:10.1016/0020-0190(81)90048-X;
recorded in M. Lampis, K. Makino, V. Mitsou and Y. Uno, "Parameterized edge Hamiltonicity",
Discrete Applied Mathematics 248 (2018), 68-78, doi:10.1016/j.dam.2017.04.045, Section 1.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.LineGraphHamiltonianPathDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.LineGraphHamiltonianPath

open MetaMathlibExt.Complexity.NPComplete.HamiltonianPathUndirected
  (HamiltonianPathUndirectedInstance WellFormed HamiltonianPathUndirectedFeasible)

/-!
# HAMILTONIAN PATH IN LINE GRAPHS is NP-complete

INSTANCE: a graph `G = (V, E)` (finite, simple, undirected).
QUESTION: does the line graph `L(G)` have a Hamiltonian path, that is, is there an ordering of
all the edges of `G` in which every two consecutive edges share an endpoint?

Bertossi proves this EDGE HAMILTONIAN PATH problem NP-complete. Lampis, Makino, Mitsou and Uno
(Section 1) state it as "given an undirected graph `G(V, E)`, does there exist a permutation of
`E` such that every two consecutive edges in the permutation share an endpoint?", which
"corresponds to the restriction of (vertex) Hamiltonian Path to line graphs", and record that it
"has long been known to be NP-complete" (citing Bertossi).

The graph `G` is a HAMILTONIAN PATH (UNDIRECTED) instance of
`WantedExt.Complexity.NPComplete.HamiltonianPathUndirectedWanted` (vertex count and simple edge
list), well formed in that module's sense (`HamiltonianPathUndirected.WellFormed`). Its line graph
is passed
to the same module as the instance whose vertices are the edge positions `0, …, |E| - 1` and
whose edge list `lineEdges` contains the pairs `a < b` of positions whose edges share an
endpoint; this is the adjacency of Mathlib's `SimpleGraph.lineGraph` (distinct edges with a
common endpoint), and the question is that module's `HamiltonianPathUndirectedFeasible` for it.
The edge list of `G` has no repeated edge and no reversed copy, so distinct positions are distinct
edges. For `E = ∅` the empty permutation qualifies, and the empty list is a Hamiltonian path of the
line-graph instance with no vertices, so edgeless graphs are yes-instances.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **HAMILTONIAN PATH IN LINE GRAPHS belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted lineGraphHamiltonianPath_mem_NP :
    lineGraphHamiltonianPathDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to HAMILTONIAN PATH IN LINE GRAPHS.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Bertossi (1981). -/
public theorem_wanted satDec_polyManyOneRed_lineGraphHamiltonianPath :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec lineGraphHamiltonianPathDec

end MetaMathlibExt.Complexity.NPComplete.LineGraphHamiltonianPath
