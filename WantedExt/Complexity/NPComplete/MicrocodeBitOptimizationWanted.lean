/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# MICROCODE BIT OPTIMIZATION is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [PO10] MICROCODE BIT OPTIMIZATION;
E. L. Robertson, "Microcode bit optimization is NP-complete", IEEE Transactions on Computers
C-28 (1979), 316-319, doi:10.1109/TC.1979.1675353.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MicrocodeBitOptimizationDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MicrocodeBitOptimization

/-!
# MICROCODE BIT OPTIMIZATION is NP-complete

Given a finite set `A` of micro-commands, a collection `C = {C₁, …, Cₘ}` of subsets of `A`
(micro-instructions), and a positive integer `K`, is there a partition of `A` into disjoint
sets `A₁, …, Aₙ` such that no pair `Aᵢ, Cⱼ` has more than one element in common and
`∑ᵢ ⌈log₂(|Aᵢ| + 1)⌉ ≤ K`?

The micro-commands are `Fin a`; each micro-instruction is a list of distinct micro-commands, and
`K ≥ 1` (`WellFormed`). The partition is a block map `f : Fin a → Fin a`, block `b` being
`{x | f x = b}`. Every partition has at most `a` nonempty blocks, so `a` labels suffice, and an
empty block adds `⌈log₂ 1⌉ = 0` to the sum, so empty labels change nothing. `⌈log₂ m⌉` is
Mathlib's `Nat.clog 2 m`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **MICROCODE BIT OPTIMIZATION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted microcodeBitOptimization_mem_NP :
    microcodeBitOptimizationDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to MICROCODE BIT OPTIMIZATION.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [PO10]; Robertson (1979). -/
public theorem_wanted satDec_polyManyOneRed_microcodeBitOptimization :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec microcodeBitOptimizationDec

end MetaMathlibExt.Complexity.NPComplete.MicrocodeBitOptimization
