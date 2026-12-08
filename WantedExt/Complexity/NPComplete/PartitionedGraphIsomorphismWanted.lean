/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# PARTITIONED GRAPH ISOMORPHISM is NP-complete

Source:
D. S. Johnson, "The NP-completeness column: an ongoing guide" (fourth edition), Journal of
Algorithms 3 (1982), 288-300, doi:10.1016/0196-6774(82)90026-8, problem [2] PARTITIONED GRAPH
ISOMORPHISM (reference: F. Yao; transformation from EXACT COVER BY 3-SETS);
F. F. Yao, "Graph 2-isomorphism is NP-complete", Information Processing Letters 9 (1979),
68-72, doi:10.1016/0020-0190(79)90130-3.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PartitionedGraphIsomorphismDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PartitionedGraphIsomorphism

/-!
# PARTITIONED GRAPH ISOMORPHISM is NP-complete

INSTANCE: two graphs `G = (V, E)` and `H = (U, F)`, and a positive integer `K`. QUESTION: are
there partitions `E = E₁ ∪ ... ∪ E_K` and `F = F₁ ∪ ... ∪ F_K` of `E` and `F` into disjoint
(and possibly empty) sets such that `Gᵢ = (V, Eᵢ)` is isomorphic to `Hᵢ = (U, Fᵢ)` for
`1 ≤ i ≤ K`?

Graphs are given by vertex counts and edge lists, as `SimpleGraph (Fin n)` through
`Cslib.Complexity.Karp.edgeGraph`. A partition of `E` into `K` disjoint, possibly empty sets is
a family `Gs : Fin K → SimpleGraph (Fin n)` of spanning subgraphs whose edge sets are pairwise
disjoint (`Disjoint` in the lattice of simple graphs) and whose supremum is `G`; `Gᵢ = (V, Eᵢ)`
keeps every vertex of `V`, so `Gᵢ ≃g Hᵢ` (Mathlib `SimpleGraph.Iso`) is an isomorphism of
graphs on the full vertex sets `V` and `U`. The column records that the problem remains
NP-complete for `K = 2` (Yao's graph 2-isomorphism) and is equivalent to GRAPH ISOMORPHISM for
`K = 1`; here `K` is part of the instance, in binary.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **PARTITIONED GRAPH ISOMORPHISM belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted partitionedGraphIsomorphism_mem_NP :
    partitionedGraphIsomorphismDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to PARTITIONED GRAPH ISOMORPHISM.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Johnson, NP-completeness column (1982), problem [2]; Yao
(1979). -/
public theorem_wanted satDec_polyManyOneRed_partitionedGraphIsomorphism :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec partitionedGraphIsomorphismDec

end MetaMathlibExt.Complexity.NPComplete.PartitionedGraphIsomorphism
