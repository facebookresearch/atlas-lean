/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# EXPECTED RETRIEVAL COST is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [SR4] EXPECTED RETRIEVAL COST;
R. A. Cody and E. G. Coffman, Jr., "Record allocation for minimizing expected retrieval costs on
drum-like storage devices", Journal of the ACM 23 (1976), 103-115, doi:10.1145/321921.321933.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ExpectedRetrievalCostDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ExpectedRetrievalCost

/-!
# EXPECTED RETRIEVAL COST is NP-complete

INSTANCE: a set `R` of records, a rational probability `p(r) ∈ [0, 1]` for each `r ∈ R`, with
`∑_{r ∈ R} p(r) = 1`, a number `m` of sectors, and a positive integer `K`. QUESTION: is there a
partition of `R` into disjoint subsets `R₁, R₂, …, Rₘ` such that, if `p(Rᵢ) = ∑_{r ∈ Rᵢ} p(r)`
and the "latency cost" `d(i, j)` is defined to be `j - i - 1` if `1 ≤ i < j ≤ m` and to be
`m - i + j - 1` if `1 ≤ j ≤ i ≤ m`, then the sum over all ordered pairs `i, j`,
`1 ≤ i, j ≤ m`, of `p(Rᵢ) · p(Rⱼ) · d(i, j)` is at most `K`?

The partition is given by the map `f : R → Fin m` sending each record to its sector, so
`Rᵢ = f⁻¹(i)`; `f` is surjective because the blocks of a partition are nonempty (so a
yes-instance has `m ≤ |R|`). Sectors are indexed from `0` here, which leaves both
cases of `d` unchanged. A rational probability `a / b` is encoded as a pair of naturals
`(a, b)` with `0 < b`; the cost is a rational number compared with the integer `K`. Numbers use
the binary encoding.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **EXPECTED RETRIEVAL COST belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted expectedRetrievalCost_mem_NP :
    expectedRetrievalCostDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to EXPECTED RETRIEVAL COST.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SR4]; Cody and Coffman (1976).
-/
public theorem_wanted satDec_polyManyOneRed_expectedRetrievalCost :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec expectedRetrievalCostDec

end MetaMathlibExt.Complexity.NPComplete.ExpectedRetrievalCost
