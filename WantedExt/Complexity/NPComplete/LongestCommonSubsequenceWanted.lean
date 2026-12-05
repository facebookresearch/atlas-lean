/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# LONGEST COMMON SUBSEQUENCE is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), LONGEST COMMON
SUBSEQUENCE; D. Maier, "The complexity of some problems on subsequences and supersequences"
(1978).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.LongestCommonSubsequenceDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.LongestCommonSubsequence

/-!
# LONGEST COMMON SUBSEQUENCE is NP-complete

A list of binary strings (lists of Booleans) and a bound `K`. The question is whether the
strings have a common subsequence of length at least `K`. Two-string LCS is polynomial; the
number of strings is part of the input.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **LONGEST COMMON SUBSEQUENCE of a list of binary strings belongs to NP.** The number of
strings is part of the input. A yes-instance has a polynomially bounded certificate checkable in
polynomial time. -/
public theorem_wanted longestCommonSubsequence_mem_NP :
    longestCommonSubsequenceDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to LONGEST COMMON SUBSEQUENCE of a list of binary strings.** The number of
strings is part of the input. The reduction is polynomial-time and preserves the decision on every
bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), LONGEST COMMON SUBSEQUENCE; D. Maier, "The complexity of some problems on
subsequences and supersequences" (1978). -/
public theorem_wanted satDec_polyManyOneRed_longestCommonSubsequence :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec longestCommonSubsequenceDec

end MetaMathlibExt.Complexity.NPComplete.LongestCommonSubsequence
