/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# 3-DIMENSIONAL ASSIGNMENT is NP-complete

Source:
P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems*, entry
MINIMUM 3-DIMENSIONAL ASSIGNMENT (weighted version of 3-DIMENSIONAL MATCHING);
Y. Crama and F. C. R. Spieksma, "Approximation algorithms for three-dimensional assignment
problems with triangle inequalities", European Journal of Operational Research 60 (1992),
273-279, doi:10.1016/0377-2217(92)90078-N;
R. M. Karp, "Reducibility among combinatorial problems", Complexity of Computer Computations,
Plenum Press (1972), 85-103, doi:10.1007/978-1-4684-2001-2_9 (3-DIMENSIONAL MATCHING).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ThreeDimensionalAssignmentDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ThreeDimensionalAssignment

/-!
# 3-DIMENSIONAL ASSIGNMENT is NP-complete

INSTANCE: three sets `X`, `Y` and `W`, a cost function `c : X × Y × W → ℕ`, and a positive
integer `K`.
QUESTION: is there an assignment `A`, i.e. a subset `A ⊆ X × Y × W` such that every element of
`X ∪ Y ∪ W` belongs to exactly one triple in `A`, of cost `∑_{(x, y, w) ∈ A} c(x, y, w) ≤ K`?
(The decision version of the compendium's MINIMUM 3-DIMENSIONAL ASSIGNMENT, the weighted
version of 3-DIMENSIONAL MATCHING: with costs `0` on the given triples and `K + 1` elsewhere,
an assignment of cost at most `K` is a perfect 3-dimensional matching.)

The sets are `X = Fin p`, `Y = Fin q`, `W = Fin r` (disjoint, as the three coordinates of a
triple), and the cost function is the `p × q × r` table of its values, `c(x, y, w)` being entry
`w` of entry `y` of entry `x`; costs and `K` in binary.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **3-DIMENSIONAL ASSIGNMENT belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted threeDimensionalAssignment_mem_NP :
    threeDimensionalAssignmentDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to 3-DIMENSIONAL ASSIGNMENT.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Crescenzi and Kann, MINIMUM 3-DIMENSIONAL ASSIGNMENT; Crama
and Spieksma (1992); Karp (1972). -/
public theorem_wanted satDec_polyManyOneRed_threeDimensionalAssignment :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec threeDimensionalAssignmentDec

end MetaMathlibExt.Complexity.NPComplete.ThreeDimensionalAssignment
