/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import MathlibExt.GameTheory.SocialChoice.ApprovalCommitteeResolute

/-! # Priceable committees in approval elections -/

namespace MathlibExt.GameTheory.SocialChoice.ApprovalCommittee

@[expose] public section

-- A committee supported by a common candidate price and voter payments.
def IsPriceable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    (A : V → Finset C) (W : Finset C) : Prop :=
  ∃ (p : ℝ) (payment : V → C → ℝ),
    0 < p ∧
    (∀ (i : V) (c : C), 0 ≤ payment i c) ∧
    (∀ i : V, ∑ c : C, payment i c ≤ 1) ∧
    (∀ (i : V) (c : C), c ∉ A i → payment i c = 0) ∧
    (∀ c : C, c ∈ W → ∑ i : V, payment i c = p) ∧
    (∀ c : C, c ∉ W → ∑ i : V, payment i c = 0) ∧
    (∀ c : C, c ∉ W →
      ∑ i ∈ Finset.univ.filter (fun i : V => c ∈ A i),
        (1 - ∑ c' : C, payment i c') ≤ p)

/-- **Priceable committee in an approval election.** For finite sets of voters and candidates,
let $A_i$ be voter $i$'s approval ballot. A set $W$ of candidates is priceable if there is a
price $p>0$ and nonnegative payments such that each voter spends at most one unit and pays
only approved candidates. Each member of $W$ receives exactly $p$ in total; every other
candidate receives zero. For each candidate outside $W$, the sum of the unspent budgets of
its approving voters is at most $p$. There is no restriction on the size of $W$.

Source: D. Peters and P. Skowron, *Proportionality and the Limits of Welfarism*, EC 2020,
§4.1; arXiv:1911.11747.
Version-specific locator: arXiv:1911.11747v3, p. 13. -/
def priceableCommittee {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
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
              (1 - ∑ c' : C, payment i c') ≤ p) } :=
  ⟨IsPriceable A, fun _ => Iff.rfl⟩

end

end MathlibExt.GameTheory.SocialChoice.ApprovalCommittee
