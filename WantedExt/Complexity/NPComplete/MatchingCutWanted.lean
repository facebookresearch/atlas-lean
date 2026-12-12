/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# MATCHING CUT is NP-complete

Source:
V. Chvátal, "Recognizing decomposable graphs", Journal of Graph Theory 8(1) (1984), 51-53,
doi:10.1002/jgt.3190080106 (recognizing decomposable graphs is NP-complete, already for graphs
of maximum degree 4).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MatchingCutDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MatchingCut

/-!
# MATCHING CUT is NP-complete

INSTANCE: a graph `G = (V, E)`.
QUESTION: is `G` decomposable, that is, can its vertices be colored red and blue so that each
color appears on at least one vertex and each vertex `v` has at most one neighbor with a color
different from that of `v`?

Equivalently, `G` has a matching cut: a partition of `V` into two nonempty parts (the color
classes) whose crossing edges are pairwise disjoint, since a vertex with two neighbors on the
other side would meet two crossing edges. A coloring is a function `Fin n → Bool`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **MATCHING CUT belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem_wanted matchingCut_mem_NP :
    matchingCutDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to MATCHING CUT.** The reduction is polynomial-time and preserves the decision
on every bit string.

For the underlying NP-hardness result: Chvátal (1984). -/
public theorem_wanted satDec_polyManyOneRed_matchingCut :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec matchingCutDec

end MetaMathlibExt.Complexity.NPComplete.MatchingCut
