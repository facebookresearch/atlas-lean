/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# DIRECTED DISJOINT PATHS is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), DISJOINT PATHS; S.
Fortune, J. Hopcroft, and J. Wyllie, "The directed subgraph homeomorphism problem" (1980).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.DirectedDisjointPathsDefs


@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DirectedDisjointPaths

/-!
# DIRECTED DISJOINT PATHS is NP-complete

A directed graph and a list of source-target pairs. The question is whether there are pairwise
vertex-disjoint directed paths joining each pair, with paths simple and endpoints matching the
pairs.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **DIRECTED DISJOINT PATHS belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted directedDisjointPaths_mem_NP :
    directedDisjointPathsDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to DIRECTED DISJOINT PATHS.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), DISJOINT PATHS; S. Fortune, J. Hopcroft, and J. Wyllie, "The directed
subgraph homeomorphism problem" (1980). -/
public theorem_wanted satDec_polyManyOneRed_directedDisjointPaths :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec directedDisjointPathsDec

end MetaMathlibExt.Complexity.NPComplete.DirectedDisjointPaths
