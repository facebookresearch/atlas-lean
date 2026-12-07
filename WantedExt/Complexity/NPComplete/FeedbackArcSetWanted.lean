/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# FEEDBACK ARC SET is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), FEEDBACK ARC SET; R. M.
Karp, "Reducibility among combinatorial problems" (1972).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.FeedbackArcSetDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackArcSet

/-!
# FEEDBACK ARC SET is NP-complete

A directed graph and a bound `K`. The question is whether at most `K` arcs can be removed to
make the digraph acyclic, equivalently whether some vertex ordering has at most `K` backward
arcs.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **FEEDBACK ARC SET belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem_wanted feedbackArcSet_mem_NP :
    feedbackArcSetDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to FEEDBACK ARC SET.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), FEEDBACK ARC SET; R. M. Karp, "Reducibility among combinatorial problems"
(1972). -/
public theorem_wanted satDec_polyManyOneRed_feedbackArcSet :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec feedbackArcSetDec

end MetaMathlibExt.Complexity.NPComplete.FeedbackArcSet
