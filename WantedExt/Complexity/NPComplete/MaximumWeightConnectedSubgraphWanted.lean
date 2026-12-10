/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# MAXIMUM WEIGHT CONNECTED SUBGRAPH is NP-complete

Source:
D. S. Johnson, "The NP-completeness column: an ongoing guide", Journal of Algorithms 6 (1985),
145-159, doi:10.1016/0196-6774(85)90025-2, problem [5] MAXIMUM WEIGHT CONNECTED SUBGRAPH
(reference: A. Vergis, manuscript, 1983, not available; transformation from STEINER TREE IN
GRAPHS [ND12]).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Karp.Color
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraph

/-!
# MAXIMUM WEIGHT CONNECTED SUBGRAPH is NP-complete

INSTANCE: a graph `G = (V, E)`, an integral (and possibly negative) weight `w(v)` for each
`v ∈ V`, and a bound `B`.
QUESTION: is there a connected subgraph of `G` whose total vertex weight is at least `B`?

Johnson reports the problem NP-complete (Vergis, by a transformation from STEINER TREE IN
GRAPHS), even for planar `G` of maximum degree 3 with all weights `+1` or `-1`.

The vertices are `0, ..., n - 1`, the graph is given by a simple edge list
(`Cslib.Complexity.Karp.edgeGraph`), and the weights by a list of length `n`. Weights and `B`
are integers, each given as a (positive part, negative part) pair as in `ZeroOneILPWanted`;
numbers use the binary encoding. Only the vertex set of the subgraph enters its weight, and a
vertex set `S` carries a connected subgraph of `G` exactly when the subgraph of `G` induced on
`S` is connected, so the question asks for a vertex set `S` whose induced subgraph is connected
(Mathlib's `SimpleGraph.Connected`, which requires `S` nonempty) with `∑_{v ∈ S} w(v) ≥ B`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **MAXIMUM WEIGHT CONNECTED SUBGRAPH belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted maximumWeightConnectedSubgraph_mem_NP :
    maximumWeightConnectedSubgraphDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to MAXIMUM WEIGHT CONNECTED SUBGRAPH.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Johnson (1985), NP-completeness column, problem [5]
(Vergis). -/
public theorem_wanted satDec_polyManyOneRed_maximumWeightConnectedSubgraph :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec maximumWeightConnectedSubgraphDec

end MetaMathlibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraph
