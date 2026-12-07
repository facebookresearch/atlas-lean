/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic
public import MathlibExt.GameTheory.SocialChoice.ApprovalCommitteeResolute

namespace MathlibExt.GameTheory.SocialChoice.ApprovalCommittee

@[expose] public section

/-- **Priceable committees in approval elections.** The priceability predicate for the finite
approval profile `A`, using the ballots and candidate sets of `resoluteApprovalCommittee`.
A set `W` is priceable exactly when there exist a common price `p > 0` and nonnegative payments
from voters to candidates such that each voter spends at most one, pays only approved candidates,
each member of `W` receives `p`, and every candidate outside `W` receives zero. For each
candidate outside `W`, its approving voters' combined remaining budget is at most `p`.
The predicate is specified for every `W`, of any size, independently of the target committee
size; it therefore also applies to committees with fewer members than that target.

Source: D. Peters and P. Skowron, *Proportionality and the Limits of Welfarism*, EC 2020,
§4.1; arXiv:1911.11747. -/
public def_wanted priceableCommittee {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    (A : V → Finset C) :
    { IsPriceable : Finset C → Prop //
      ∀ W : Finset C, IsPriceable W ↔
        ∃ (p : ℝ) (payment : V → C → ℝ),
          0 < p ∧
          (∀ (i : V) (c : C), 0 ≤ payment i c) ∧
          (∀ i : V, ∑ c : C, payment i c ≤ 1) ∧
          (∀ (i : V) (c : C), c ∉ A i → payment i c = 0) ∧
          (∀ c : C, c ∈ W → ∑ i : V, payment i c = p) ∧
          (∀ c : C, c ∉ W → ∑ i : V, payment i c = 0) ∧
          (∀ c : C, c ∉ W →
            ∑ i ∈ Finset.univ.filter (fun i : V => c ∈ A i),
              (1 - ∑ c' : C, payment i c') ≤ p) }

end

end MathlibExt.GameTheory.SocialChoice.ApprovalCommittee
