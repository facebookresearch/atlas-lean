/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# MINIMUM LATENCY ON WEIGHTED TREES is NP-complete

Source:
R. Sitters, "The minimum latency problem is NP-hard for weighted trees", Integer Programming
and Combinatorial Optimization (IPCO 2002), LNCS 2337, 230-239,
doi:10.1007/3-540-47867-1_17, Corollary 2 (ii).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MinimumLatencyWeightedTreesDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumLatencyWeightedTrees

/-!
# MINIMUM LATENCY ON WEIGHTED TREES is NP-complete

INSTANCE: a tree `T = (V, E)` with a length `l(e) ∈ ℤ⁺` for each edge `e ∈ E`, a root `r ∈ V`,
and a bound `K`. QUESTION: is there a walk in `T` that starts at `r` and visits every vertex
whose total latency, the sum over all vertices `v` of the arrival time at `v` (the length of the
walk from `r` up to its first visit of `v`), is at most `K`?

This is the minimum latency (traveling repairman) problem for the metric of an edge-weighted
tree, in decision form: Sitters (2002) defines the arrival time at a point as the distance
traveled from the origin until the point is reached, and proves the problem strongly NP-hard for
edge-weighted trees in which every vertex has weight `1` and every edge length is an integer at
least `1` (Corollary 2 (ii); Theorem 1 is the vertex-weighted form). The arrival time of the
root is `0`. A tour in the tree metric is a walk in the tree, so the tour is given as a
`SimpleGraph.Walk` from the root; it need not return to the root, which does not change any
arrival time. Some optimal walk follows, for an order of the vertices, the tree path between
consecutive ones, so it has fewer than `n²` edges and a certificate of polynomial size exists.
The parent problem on general metrics is
`WantedExt.Complexity.NPComplete.TravelingRepairmanWanted`. Binary encoding of all numbers.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **MINIMUM LATENCY ON WEIGHTED TREES belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted minimumLatencyWeightedTrees_mem_NP :
    minimumLatencyWeightedTreesDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to MINIMUM LATENCY ON WEIGHTED TREES.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Sitters (2002), Corollary 2 (ii). -/
public theorem_wanted satDec_polyManyOneRed_minimumLatencyWeightedTrees :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec minimumLatencyWeightedTreesDec

end MetaMathlibExt.Complexity.NPComplete.MinimumLatencyWeightedTrees
