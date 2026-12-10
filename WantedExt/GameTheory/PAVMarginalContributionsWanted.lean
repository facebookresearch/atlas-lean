/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GameTheory.SocialChoice.ApprovalCommitteeResolute

@[expose] public section

namespace MathlibExt.GameTheory.SocialChoice.ApprovalCommittee

/-- **Marginal contributions under proportional approval voting.** In a finite approval
election with ballots `A` and committee size `1 ≤ k ≤ |C|`, every committee `W` of size `k`
has total removal contribution equal to the number of voters approving at least one member
of `W`, which is at most the number of voters. Adding any candidate `c ∉ W` increases the
PAV score by the sum, over voters approving `c`, of `1 / (|A i ∩ W| + 1)`.

The score is the existing rational-valued `pavScore`, using harmonic numbers. The electorate
is the finite type `V`, so `n = Fintype.card V`; ballots may be empty.

Sources: H. Aziz, M. Brill, V. Conitzer, E. Elkind, R. Freeman and T. Walsh,
*Justified Representation in Approval-Based Committee Voting*, Social Choice and Welfare
48(2) (2017) 461–485, Theorem 6 and its proof, p. 471 (the removal contributions; also
arXiv:1407.8269v4, pp. 10–11); M. Lackner and P. Skowron, *Multi-Winner Voting with Approval
Preferences*, SpringerBriefs in Intelligent Systems (2023), Section 4.2, proof of Theorem 4.3
(the addition formula), arXiv:2007.01795v5, p. 61. -/
public theorem_wanted pavScore_marginal_contributions {V C : Type*} [Fintype V]
    [Fintype C] [DecidableEq C] (A : V → Finset C) (k : ℕ)
    (hk_pos : 1 ≤ k) (hk_le : k ≤ Fintype.card C) (W : Finset C) (hW : W.card = k) :
    (∑ w ∈ W, (pavScore A W - pavScore A (W.erase w))) =
        ((Finset.univ.filter fun i => (A i ∩ W).Nonempty).card : ℚ) ∧
      (Finset.univ.filter fun i => (A i ∩ W).Nonempty).card ≤ Fintype.card V ∧
      ∀ c : C, c ∉ W →
        pavScore A (insert c W) - pavScore A W =
          ∑ i ∈ Finset.univ.filter (fun i => c ∈ A i),
            (1 : ℚ) / ((A i ∩ W).card + 1)

end MathlibExt.GameTheory.SocialChoice.ApprovalCommittee
