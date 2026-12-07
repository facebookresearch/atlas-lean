/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# COGRAPH EDITING is NP-complete

Source:
Y. Liu, J. Wang, J. Guo and J. Chen, "Complexity and parameterized algorithms for Cograph
Editing", Theoretical Computer Science 461 (2012), 45-54, doi:10.1016/j.tcs.2011.11.040.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.CographEditingDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CographEditing

/-!
# COGRAPH EDITING is NP-complete

INSTANCE: a graph `G = (V, E)` (finite, simple, undirected) and a nonnegative integer `K`.
QUESTION: can `G` be made `P₄`-free (a cograph) by adding and deleting at most `K` edges?

The edited graph is a `SimpleGraph` `H` on the same vertices; the edges added or deleted are the
symmetric difference `symmDiff G.edgeSet H.edgeSet`. `H` is `P₄`-free when the path on four
vertices (Mathlib's `SimpleGraph.pathGraph 4`) is not an induced subgraph of `H` (Mathlib's
`SimpleGraph.IsIndContained`, as in `InducedPathWanted`); the `P₄`-free graphs are exactly the
cographs.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **COGRAPH EDITING belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem_wanted cographEditing_mem_NP :
    cographEditingDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to COGRAPH EDITING.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Liu, Wang, Guo and Chen (2012). -/
public theorem_wanted satDec_polyManyOneRed_cographEditing :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec cographEditingDec

end MetaMathlibExt.Complexity.NPComplete.CographEditing
