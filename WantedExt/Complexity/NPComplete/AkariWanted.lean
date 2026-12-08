/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# AKARI (LIGHT UP) is NP-complete

Source:
Brandon McPhail, "Light Up is NP-complete", unpublished manuscript, 2005.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.AkariDefs


@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Akari

/-!
# AKARI (LIGHT UP) is NP-complete

A board of cells: `0` empty, `1` wall, `2 + k` a numbered wall requiring exactly `k`
orthogonally adjacent bulbs. The question is whether bulbs can be placed on empty cells so that
every empty cell is illuminated (a bulb shines along its row and column until a wall), no bulb
illuminates another bulb, and every numbered wall has exactly the indicated number of
orthogonally adjacent bulbs.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **AKARI (LIGHT UP) belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem_wanted akari_mem_NP :
    akariDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to AKARI (LIGHT UP).** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Brandon McPhail, "Light Up is NP-complete", unpublished
manuscript, 2005. -/
public theorem_wanted satDec_polyManyOneRed_akari :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec akariDec

end MetaMathlibExt.Complexity.NPComplete.Akari
