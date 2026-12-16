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

/-- **Cohesive groups in an approval election.** For a finite voter type `V` and a
finite candidate type `C`, approval ballots `A`, committee size `1 ≤ k ≤ |C|`, and `1 ≤ ℓ ≤ k`,
the predicate to be supplied holds for a voter group `N` exactly when `|N| ≥ ℓ n / k` and at
least `ℓ` candidates are approved by every voter in `N`, where `n = Fintype.card V`.

The size threshold is written `ℓ * n ≤ k *
|N|`, equivalent to the rational comparison since `k ≥ 1`. Common approvals are counted among
all candidates, including for an empty group. For `ℓ = 1`, the specification says that at least
`n / k` voters share an approved candidate, which is the group hypothesis in `ProvidesJR`.
Cohesiveness does not depend on the chosen committee; committees are the `k`-element candidate
sets of the imported election model.

Source: H. Aziz, M. Brill, V. Conitzer, E. Elkind, R. Freeman and T. Walsh, *Justified
Representation in Approval-Based Committee Voting*, Social Choice and Welfare 48(2) (2017);
arXiv:1407.8269. -/
public def_wanted cohesiveGroup {V C : Type*} [Fintype V] [Fintype C]
    [DecidableEq C]
    (A : V → Finset C) (k : ℕ) (hk : 1 ≤ k) (hkC : k ≤ Fintype.card C)
    (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k) :
    {P : Finset V → Prop // ∀ N : Finset V,
      P N ↔ ℓ * Fintype.card V ≤ k * N.card ∧
        ℓ ≤ (Finset.univ.filter fun c => ∀ i ∈ N, c ∈ A i).card}

end MathlibExt.GameTheory.SocialChoice.ApprovalCommittee
