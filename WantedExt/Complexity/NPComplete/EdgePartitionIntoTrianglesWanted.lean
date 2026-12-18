/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# EDGE PARTITION INTO TRIANGLES is NP-complete

Source:
I. Holyer, "The NP-completeness of some edge-partition problems", SIAM Journal on Computing
10(4) (1981), 713-717, doi:10.1137/0210054 (for each fixed `n ≥ 3` it is NP-complete to
determine whether an arbitrary graph can be edge-partitioned into subgraphs isomorphic to the
complete graph `K_n`; here `n = 3`).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.EdgePartitionIntoTrianglesDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EdgePartitionIntoTriangles

/-!
# EDGE PARTITION INTO TRIANGLES is NP-complete

INSTANCE: a graph `G = (V, E)`.
QUESTION: can `G` be edge-partitioned into subgraphs isomorphic to the complete graph `K₃`, that
is, is there a collection of triangles of `G` such that every edge of `G` lies in exactly one of
them?

A triangle of `G` is a set of three vertices that is a clique, Mathlib's
`SimpleGraph.IsNClique 3`; its subgraph is the `K₃` on those vertices, and an edge `uv` lies in
it when both `u` and `v` do. Every edge of every chosen triangle is an edge of `G`, so covering
each edge of `G` exactly once is an edge partition.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **EDGE PARTITION INTO TRIANGLES belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted edgePartitionIntoTriangles_mem_NP :
    edgePartitionIntoTrianglesDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to EDGE PARTITION INTO TRIANGLES.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Holyer (1981). -/
public theorem_wanted satDec_polyManyOneRed_edgePartitionIntoTriangles :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec edgePartitionIntoTrianglesDec

end MetaMathlibExt.Complexity.NPComplete.EdgePartitionIntoTriangles
