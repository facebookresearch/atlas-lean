/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# LINEAR ORDERING (TOURNAMENTS) is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), LINEAR ORDERING; N. Alon,
"Ranking tournaments" (2006) and the feedback arc set literature.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.LinearOrderingTournamentDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.LinearOrderingTournament

/-!
# LINEAR ORDERING (TOURNAMENTS) is NP-complete

A tournament (for every distinct pair of vertices exactly one direction is an edge) and a bound
`K`. The question is whether some vertex ordering has at least `K` forward arcs, witnessed by a
sublist of at least `K` forward edges.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **LINEAR ORDERING (TOURNAMENTS) belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted linearOrderingTournament_mem_NP :
    linearOrderingTournamentDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to LINEAR ORDERING (TOURNAMENTS).** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), LINEAR ORDERING; N. Alon, "Ranking tournaments" (2006) and the feedback
arc set literature. -/
public theorem_wanted satDec_polyManyOneRed_linearOrderingTournament :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec linearOrderingTournamentDec

end MetaMathlibExt.Complexity.NPComplete.LinearOrderingTournament
