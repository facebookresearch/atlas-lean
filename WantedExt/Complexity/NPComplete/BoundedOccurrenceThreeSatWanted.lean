/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# 3-SAT WITH BOUNDED OCCURRENCES is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-
Completeness* (1979), 3-SAT with bounded occurrences; C. A. Tovey, "A simplified NP-complete
satisfiability problem" (1984).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Karp.ThreeSat
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.BoundedOccurrenceThreeSatDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BoundedOccurrenceThreeSat

/-!
# 3-SAT WITH BOUNDED OCCURRENCES is NP-complete

A 3-CNF formula in which every variable occurs at most four times in total (counting positive
and negative occurrences). The question is whether the formula is satisfiable. The bound is
four: with at most three occurrences per variable, every such 3-CNF formula is satisfiable.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from 3SAT (`Cslib.Complexity.Karp.sat3Dec`).
-/

/-- **3-SAT WITH BOUNDED OCCURRENCES belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted boundedOccurrenceThreeSat_mem_NP :
    boundedOccurrenceThreeSatDec ∈ Cslib.Complexity.NP

/-- **3SAT reduces to 3-SAT WITH BOUNDED OCCURRENCES.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability: A Guide to the Theory of NP-Completeness* (1979), 3-SAT with bounded occurrences;
C. A. Tovey, "A simplified NP-complete satisfiability problem" (1984). -/
public theorem_wanted sat3Dec_polyManyOneRed_boundedOccurrenceThreeSat :
    Cslib.Complexity.PolyManyOneRed
      Cslib.Complexity.Karp.sat3Dec boundedOccurrenceThreeSatDec

end MetaMathlibExt.Complexity.NPComplete.BoundedOccurrenceThreeSat
