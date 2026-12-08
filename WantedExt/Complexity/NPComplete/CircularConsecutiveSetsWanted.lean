/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# CIRCULAR CONSECUTIVE SETS is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [SR18] CONSECUTIVE SETS, p. 230,
comment ("The variant in which we ask only that the elements of each Σᵢ occur in a
consecutive block of |Σᵢ| symbols of the string ww (i.e., we allow blocks that circulate from
the end of w back to its beginning) is also NP-complete [Booth, 1975]");
K. S. Booth, *PQ-Tree Algorithms*, Ph.D. thesis, University of California, Berkeley (1975).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.CircularConsecutiveSetsDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CircularConsecutiveSets

/-!
# CIRCULAR CONSECUTIVE SETS is NP-complete

INSTANCE: a finite alphabet `Σ`, a collection `C = {Σ₁, Σ₂, ..., Σₙ}` of subsets of `Σ`, and a
positive integer `K`. QUESTION: is there a string `w ∈ Σ*` with `|w| ≤ K` such that, for each
`i`, the elements of `Σᵢ` occur in a consecutive block of `|Σᵢ|` symbols of the string `ww`
(blocks may circulate from the end of `w` back to its beginning)?

This is the variant of CONSECUTIVE SETS ([SR18]) recorded in Garey and Johnson's comment. The
alphabet is `Σ = {0, ..., s - 1}`. Each subset `Σᵢ` is a list of symbols without repetitions,
so `|Σᵢ|` is its length. The elements of `Σᵢ` occur in a consecutive block of `|Σᵢ|` symbols of
`ww` exactly when some contiguous sublist (`List.IsInfix`) of `w ++ w` is a permutation
(`List.Perm`) of `Σᵢ`. Symbols may repeat in `w`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **CIRCULAR CONSECUTIVE SETS belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted circularConsecutiveSets_mem_NP :
    circularConsecutiveSetsDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to CIRCULAR CONSECUTIVE SETS.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SR18], comment; Booth (1975). -/
public theorem_wanted satDec_polyManyOneRed_circularConsecutiveSets :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec circularConsecutiveSetsDec

end MetaMathlibExt.Complexity.NPComplete.CircularConsecutiveSets
