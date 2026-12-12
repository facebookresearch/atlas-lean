/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# MINIMUM FILL-IN (CHORDAL COMPLETION) is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), MINIMUM FILL-IN; M.
Yannakakis, "Computing the minimum fill-in is NP-complete" (1981).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MinimumFillInDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumFillIn

/-!
# MINIMUM FILL-IN (CHORDAL COMPLETION) is NP-complete

An undirected graph and a bound `K`. The question is whether at most `K` edges can be added so
that the resulting graph is chordal, witnessed by a perfect elimination ordering: a vertex
ordering in which, for every vertex, its later neighbors form a clique in the augmented graph.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **MINIMUM FILL-IN (CHORDAL COMPLETION) belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem_wanted minimumFillIn_mem_NP :
    minimumFillInDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to MINIMUM FILL-IN (CHORDAL COMPLETION).** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), MINIMUM FILL-IN; M. Yannakakis, "Computing the minimum fill-in is
NP-complete" (1981). -/
public theorem_wanted satDec_polyManyOneRed_minimumFillIn :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec minimumFillInDec

end MetaMathlibExt.Complexity.NPComplete.MinimumFillIn
