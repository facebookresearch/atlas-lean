/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# SHORTEST COMMON SUPERSEQUENCE is NP-complete

Source:
K.-J. Räihä and E. Ukkonen, "The shortest common supersequence problem over binary alphabet is
NP-complete", Theoretical Computer Science 16 (1981), 187-198. (D. Maier, "The complexity of
some problems on subsequences and supersequences", JACM 25 (1978), 322-336, proves SCS only for
a five-symbol alphabet; the binary case is Räihä-Ukkonen.)
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ShortestCommonSupersequenceDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ShortestCommonSupersequence

/-!
# SHORTEST COMMON SUPERSEQUENCE is NP-complete

A list of binary strings and a bound `K`. The question is whether the strings have a common
supersequence of length at most `K`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **SHORTEST COMMON SUPERSEQUENCE belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted shortestCommonSupersequence_mem_NP :
    shortestCommonSupersequenceDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to SHORTEST COMMON SUPERSEQUENCE.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: K.-J. Räihä and E. Ukkonen, "The shortest common
supersequence problem over binary alphabet is NP-complete", Theoretical Computer Science 16
(1981), 187-198. (D. Maier, "The complexity of some problems on subsequences and supersequences",
JACM 25 (1978), 322-336, proves SCS only for a five- symbol alphabet; the binary case is
Räihä-Ukkonen.) -/
public theorem_wanted satDec_polyManyOneRed_shortestCommonSupersequence :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec shortestCommonSupersequenceDec

end MetaMathlibExt.Complexity.NPComplete.ShortestCommonSupersequence
