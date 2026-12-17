/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# ENVY-FREE ALLOCATION OF INDIVISIBLE GOODS is NP-complete

Source:
R. J. Lipton, E. Markakis, E. Mossel, and A. Saberi, "On approximately fair allocations of
indivisible goods", Proceedings of the 5th ACM Conference on Electronic Commerce (EC 2004),
125-131, doi:10.1145/988772.988792, Section 3.1.1.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.EnvyFreeAllocationDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EnvyFreeAllocation

/-!
# ENVY-FREE ALLOCATION OF INDIVISIBLE GOODS is NP-complete

INSTANCE: a set `N = {1, ..., n}` of players, a set `M = {1, ..., m}` of indivisible goods, and
additive utilities given by an `n × m` matrix `V = (v_{p,i})` of nonnegative integers, so that
player `p` values a bundle `S ⊆ M` at `v_p(S) = ∑_{i ∈ S} v_{p,i}`.
QUESTION: is there an allocation `A = (A_1, ..., A_n)`, a partition of `M` in which some `A_p`
may be empty, that is envy-free, i.e. `v_p(A_q) ≤ v_p(A_p)` for all players `p` and `q`?

The definitions are those of Lipton, Markakis, Mossel and Saberi (Section 2: an allocation is a
partition of all goods into the players' bundles, player `p` envies `q` if
`v_p(A_p) < v_p(A_q)`; Section 3.1: additive utilities given by the matrix `V`). Their Section
3.1.1 states that deciding whether an envy-free allocation exists is NP-complete, already for
two players with the same utility function, where it is PARTITION. Membership in NP is
immediate: the allocation is the certificate.

Players are the rows of `V` and goods are `0, ..., m - 1`. An allocation assigns every good to
exactly one player, a function `A : Fin m → Fin n`; the bundle of `q` is `A⁻¹(q)`. Utilities
use the canonical binary encoding (for fixed `n` the problem is only weakly NP-complete).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **ENVY-FREE ALLOCATION OF INDIVISIBLE GOODS belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem_wanted envyFreeAllocation_mem_NP :
    envyFreeAllocationDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to ENVY-FREE ALLOCATION OF INDIVISIBLE GOODS.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Lipton, Markakis, Mossel, and Saberi (2004), Section 3.1.1.
-/
public theorem_wanted satDec_polyManyOneRed_envyFreeAllocation :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec envyFreeAllocationDec

end MetaMathlibExt.Complexity.NPComplete.EnvyFreeAllocation
