/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# ACHROMATIC NUMBER is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), ACHROMATIC NUMBER; M.
Farber et al., "The achromatic number of graphs" (1986).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.AchromaticNumberDefs


@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.AchromaticNumber

/-!
# ACHROMATIC NUMBER is NP-complete

An undirected graph and a bound `K`. The question is whether the achromatic number is at least
`K`: a proper coloring using some number `q ≥ K` of colors (colors `0, …, q - 1`, all used)
such that every pair of used colors appears on some edge.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **ACHROMATIC NUMBER belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem_wanted achromaticNumber_mem_NP :
    achromaticNumberDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to ACHROMATIC NUMBER.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), ACHROMATIC NUMBER; M. Farber et al., "The achromatic number of graphs"
(1986). -/
public theorem_wanted satDec_polyManyOneRed_achromaticNumber :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec achromaticNumberDec

end MetaMathlibExt.Complexity.NPComplete.AchromaticNumber
