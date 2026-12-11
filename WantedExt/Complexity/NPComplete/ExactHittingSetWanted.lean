/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ExactHittingSetDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ExactHittingSet

/-!
# Karp's HITTING SET (exact hitting set) is NP-complete

Karp, *Reducibility among combinatorial problems*, in R. E. Miller and J. W. Thatcher (eds.),
*Complexity of Computer Computations*, Plenum Press, 1972, 85–103, Main Theorem, problem 15
(p. 95): given a family `{U_i}` of subsets of `{s_j, j = 1, …, r}`, decide whether there is a set
`W` with `|W ∩ U_i| = 1` for each `i`. Karp reduces EXACT COVER to it by exchanging the roles of
sets and elements (p. 99).

This is the *exact* hitting set problem. The problem usually called HITTING SET today (Garey and
Johnson, *Computers and Intractability*, 1979) asks instead for a set of at most `K`
elements meeting every `U_i`; it is a different problem.

Encoding: an instance is the number `r` of elements and a list of subsets of `0, …, r - 1`,
decoded from a bitstring with the repository's canonical `MetaMathlibExt.BitstringEncoding`.
Undecodable bitstrings, and bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **Karp's HITTING SET belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem_wanted exactHittingSet_mem_NP :
    exactHittingSetDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to Karp's HITTING SET.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: R. M. Karp, "Reducibility among combinatorial problems",
1972, Main Theorem, problem 15, by the reduction EXACT COVER ∝ HITTING SET on p. 99. -/
public theorem_wanted satDec_polyManyOneRed_exactHittingSet :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec exactHittingSetDec

end MetaMathlibExt.Complexity.NPComplete.ExactHittingSet
