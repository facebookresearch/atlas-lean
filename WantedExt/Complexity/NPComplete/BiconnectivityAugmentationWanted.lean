/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# BICONNECTIVITY AUGMENTATION is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [ND18] BICONNECTIVITY AUGMENTATION;
K. P. Eswaran and R. E. Tarjan, "Augmentation problems", SIAM Journal on Computing 5 (1976),
653-665, doi:10.1137/0205044.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.BiconnectivityAugmentationDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BiconnectivityAugmentation

/-!
# BICONNECTIVITY AUGMENTATION is NP-complete

Given a graph `G = (V, E)`, a weight `w({u, v}) ∈ Z⁺` for each unordered pair `{u, v}` of
vertices from `V`, and a positive integer `B`, is there a set `E'` of unordered pairs of
vertices from `V` such that `∑_{e ∈ E'} w(e) ≤ B` and the graph `G' = (V, E ∪ E')` is
biconnected, i.e., cannot be disconnected by removing a single vertex?

The vertices are `0, ..., n - 1` with `n ≥ 3`; biconnectivity is
`SimpleGraph.IsVertexConnected 2` (`MathlibExt`): more than two vertices, connected, and
connected after deleting any one vertex. The weights are an `n × n` symmetric matrix whose
off-diagonal entries are positive (the diagonal is never used). `E'` is a list of pairs of
distinct vertices; listing a pair twice only adds its weight twice.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **BICONNECTIVITY AUGMENTATION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted biconnectivityAugmentation_mem_NP :
    biconnectivityAugmentationDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to BICONNECTIVITY AUGMENTATION.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [ND18]; Eswaran and Tarjan
(1976). -/
public theorem_wanted satDec_polyManyOneRed_biconnectivityAugmentation :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec biconnectivityAugmentationDec

end MetaMathlibExt.Complexity.NPComplete.BiconnectivityAugmentation
