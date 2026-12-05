/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# NONOGRAM is NP-complete

Source:
N. Ueda and T. Nagao, "NP-completeness results for nonogram via parsimonious reductions"
(1996).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.NonogramDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Nonogram

/-!
# NONOGRAM is NP-complete

Row and column run-length clues for a two-color picture. The question is whether there is a
picture (rows of Booleans) whose rows and columns have exactly the given runs of consecutive
true cells, where runs are the maximal blocks of true cells in order.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **NONOGRAM belongs to NP.** A yes-instance has a polynomially bounded certificate checkable in
polynomial time. -/
public theorem_wanted nonogram_mem_NP :
    nonogramDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to NONOGRAM.** The reduction is polynomial-time and preserves the decision on
every bit string.

For the underlying NP-hardness result: N. Ueda and T. Nagao, "NP-completeness results for nonogram
via parsimonious reductions" (1996). -/
public theorem_wanted satDec_polyManyOneRed_nonogram :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec nonogramDec

end MetaMathlibExt.Complexity.NPComplete.Nonogram
