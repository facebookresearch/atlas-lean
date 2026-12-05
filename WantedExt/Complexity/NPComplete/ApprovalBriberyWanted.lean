/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# APPROVAL BRIBERY is NP-complete

Source:
P. Faliszewski, E. Hemaspaandra and L. A. Hemaspaandra, "How hard is bribery in elections?",
Journal of Artificial Intelligence Research 35 (2009), 485-532, doi:10.1613/jair.2676,
Theorem 4.2 (approval-bribery is NP-complete).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ApprovalBriberyDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ApprovalBribery

/-!
# APPROVAL BRIBERY is NP-complete

INSTANCE: a set `C` of candidates, a collection `V` of voters specified by their approval
vectors (each voter approves or disapproves of each candidate), a distinguished candidate
`p ∈ C`, and a nonnegative integer `k`. QUESTION: is it possible to make `p` a winner of the
approval election by changing the approval vectors of at most `k` voters? In approval voting
the candidates with the most approvals win; `p` is a winner when no candidate has more
approvals than `p` (the nonunique-winner model, the paper's default). A bribed voter's approval
vector may be replaced by any approval vector. Voters are unweighted and unpriced.

The candidates are `0, ..., c - 1`, and an approval vector is a list of `c` Booleans, entry `x`
being `true` when the voter approves of candidate `x`. `V` is a list (a multiset: equal votes
may repeat), and the voters whose vectors change are the positions at which the new list
differs from the old one.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **APPROVAL BRIBERY belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem_wanted approvalBribery_mem_NP :
    approvalBriberyDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to APPROVAL BRIBERY.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Faliszewski, Hemaspaandra and Hemaspaandra (2009), Theorem
4.2. -/
public theorem_wanted satDec_polyManyOneRed_approvalBribery :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec approvalBriberyDec

end MetaMathlibExt.Complexity.NPComplete.ApprovalBribery
