/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# FEEDBACK VERTEX SET is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), FEEDBACK VERTEX SET.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSet

/-!
# FEEDBACK VERTEX SET is NP-complete

An undirected graph and a bound `K`. The question is whether at most `K` vertices can be
removed to make the graph acyclic, stated with the canonical `SimpleGraph.IsAcyclic` predicate
on the remaining induced subgraph.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **FEEDBACK VERTEX SET belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem_wanted feedbackVertexSet_mem_NP :
    feedbackVertexSetDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to FEEDBACK VERTEX SET.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), FEEDBACK VERTEX SET. -/
public theorem_wanted satDec_polyManyOneRed_feedbackVertexSet :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec feedbackVertexSetDec

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSet
