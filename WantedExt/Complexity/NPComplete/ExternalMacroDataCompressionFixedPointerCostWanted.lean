/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# EXTERNAL MACRO DATA COMPRESSION with fixed pointer cost h ≥ 2 is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [SR22] EXTERNAL MACRO DATA
COMPRESSION, p. 231 (comment: "Remains NP-complete even if `h` is any fixed integer 2 or
greater"; references [Storer, 1977], [Storer and Szymanski, 1978]);
J. A. Storer and T. G. Szymanski, "Data compression via textual substitution", Journal of the
ACM 29 (1982), 928-951, doi:10.1145/322344.322346.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ExternalMacroDataCompressionFixedPointerCostDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ExternalMacroDataCompressionFixedPointerCost

/-!
# EXTERNAL MACRO DATA COMPRESSION with fixed pointer cost h ≥ 2 is NP-complete

For a fixed integer `h ≥ 2`:

INSTANCE: an alphabet `Σ`, a string `s ∈ Σ*`, and a bound `B ∈ Z⁺`.
QUESTION: are there strings `D` (dictionary string) and `C` (compressed string) in
`(Σ ∪ {pᵢ : 1 ≤ i ≤ |s|})*`, where the symbols `pᵢ` are "pointers", such that
`|D| + |C| + (h - 1) · (number of occurrences of pointers in D and C) ≤ B` and such that there
is a way of identifying pointers with substrings of `D` so that `s` can be obtained from `C` by
repeatedly replacing pointers in `C` by their corresponding substrings in `D`?

This is [SR22] EXTERNAL MACRO DATA COMPRESSION
(`WantedExt.Complexity.NPComplete.ExternalMacroDataCompressionWanted`) with the pointer cost `h`
fixed instead of part of the instance. An instance is `(k, s, B)` (alphabet
`Σ = {0, …, k - 1}`); it is decided as the [SR22] instance `(k, s, h, B)` (`withCost h`), whose
`ExternalMacroDataCompression.WellFormed` (`s` over `Σ`, `h` and `B` positive) and
`ExternalMacroDataCompression.ExternalMacroDataCompressionFeasible` are reused unchanged.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **EXTERNAL MACRO DATA COMPRESSION belongs to NP for every fixed pointer cost `h ≥ 2`.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem_wanted externalMacroDataCompressionFixedPointerCost_mem_NP (h : ℕ) (hh : 2 ≤ h) :
    externalMacroDataCompressionFixedPointerCostDec h ∈ Cslib.Complexity.NP

/-- **SAT reduces to EXTERNAL MACRO DATA COMPRESSION for every fixed pointer cost `h ≥ 2`.** The
reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SR22], comment; Storer and
Szymanski (1982). -/
public theorem_wanted satDec_polyManyOneRed_externalMacroDataCompressionFixedPointerCost (h : ℕ)
    (hh : 2 ≤ h) :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec (externalMacroDataCompressionFixedPointerCostDec h)

end MetaMathlibExt.Complexity.NPComplete.ExternalMacroDataCompressionFixedPointerCost
