/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# PARTITION INTO FORESTS is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT14] PARTITION INTO
FORESTS (unpublished result; NP-complete already for `K = 2`);
S. L. Hakimi and E. F. Schmeichel, "A note on the vertex arboricity of a
graph", SIAM Journal on Discrete Mathematics 2 (1989), 64-67,
doi:10.1137/0402007 (NP-complete for `K = 2` already on planar graphs).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PartitionIntoForestsDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoForests

/-!
# PARTITION INTO FORESTS is NP-complete

INSTANCE: a graph `G = (V, E)` and a positive integer `K ≤ |V|`. QUESTION: can `V` be
partitioned into `k ≤ K` disjoint sets `V₁, ..., Vₖ` such that, for each `i`, the subgraph
induced by `Vᵢ` contains no circuits (is a forest)? This is the question whether the vertex
arboricity of `G` is at most `K`.

The partition is a block map `c : Fin n → Fin k`, block `j` being `{v | c v = j}`; empty blocks
are harmless because the bound is `k ≤ K`. "Induced subgraph" is Mathlib's `SimpleGraph.induce`
and "contains no circuits" is Mathlib's `SimpleGraph.IsAcyclic`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **PARTITION INTO FORESTS belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted partitionIntoForests_mem_NP :
    partitionIntoForestsDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to PARTITION INTO FORESTS.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT14]; Hakimi and Schmeichel
(1989). -/
public theorem_wanted satDec_polyManyOneRed_partitionIntoForests :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec partitionIntoForestsDec

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoForests
