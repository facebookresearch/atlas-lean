/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SocialChoice.EqualSharesEJR
import Mathlib.Data.Finset.Card

/-! # Priceability and completion of Equal Shares outcomes

A price certificate for the uncompleted outcome does not automatically
certify a larger set. EJR, in contrast, is monotone in the selected set.

Source: Peters and Skowron, <https://arxiv.org/abs/1911.11747v3>, §2.2, §4.1, Theorem 8.
-/

@[expose] public section

namespace MathlibExt.GameTheory.SocialChoice.ApprovalCommittee

open scoped BigOperators

variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]

/-- The normalized approval priceability predicate, with a unit budget for
each voter and a common positive price for each candidate in the outcome.
The weak residual-budget inequality is deliberate. No target size enters
this predicate, and it applies to short sets.

Source: Peters and Skowron, <https://arxiv.org/abs/1911.11747v3>, §4.1, footnote 12. -/
def Priceable (A : V → Finset C) (W : Finset C) : Prop :=
  ∃ (p : ℝ) (q : V → C → ℝ), 0 < p ∧
    (∀ i c, 0 ≤ q i c) ∧ (∀ i, ∑ c, q i c ≤ 1) ∧
    (∀ i c, c ∉ A i → q i c = 0) ∧
    (∀ c ∈ W, ∑ i, q i c = p) ∧
    (∀ c, c ∉ W → ∑ i, q i c = 0) ∧
    (∀ c, c ∉ W → ∑ i ∈ Finset.univ.filter (fun i : V => c ∈ A i), (1 - ∑ d, q i d) ≤ p)

/-- A terminal Equal Shares set fits the target size and is priceable in
the normalized convention. The existing payment theorem supplies the
certificate by scaling the actual round payments.

Source: Peters and Skowron, <https://arxiv.org/abs/1911.11747v3>, Proposition 2. -/
theorem IsMESOutput.card_le_and_priceable [Nonempty V] {A : V → Finset C} {k : ℕ}
    {W : Finset C} (h : IsMESOutput A k W) (hk : 1 ≤ k) (hkC : k ≤ Fintype.card C) :
    W.card ≤ k ∧ Priceable A W := by
  have hcert := (exists_isMESOutput_and_priceable A k hk hkC).2 W h
  exact ⟨hcert.1, hcert.2.1⟩

/-- The completion relation adds seats without dropping any original
winner, and ends at exactly the target cardinality. It imposes no extra
choice rule, as the EJR guarantee holds for every such completion.

Source: Peters and Skowron, <https://arxiv.org/abs/1911.11747v3>, §2.2, footnote 8. -/
def IsMESCompletion (k : ℕ) (W U : Finset C) : Prop := W ⊆ U ∧ U.card = k

omit [DecidableEq C] in
/-- A selected set no larger than `k` can be extended to size `k` whenever
there are at least `k` candidates in total.

Derived here by taking exactly the missing number of candidates from the
complement. It is not an assertion that this arbitrary extension is priceable.

Source: Peters and Skowron, <https://arxiv.org/abs/1911.11747v3>, §2.2, footnote 8. -/
theorem exists_mesCompletion {k : ℕ} {W : Finset C} (hW : W.card ≤ k)
    (hkC : k ≤ Fintype.card C) : ∃ U, IsMESCompletion k W U := by
  classical
  let rest := Finset.univ \ W
  have hcard : rest.card = Fintype.card C - W.card := by
    simp [rest, Finset.card_sdiff_of_subset (Finset.subset_univ W)]
  obtain ⟨D, hD, hDcard⟩ := Finset.exists_subset_card_eq (s := rest) (n := k - W.card) (by omega)
  have hdis : Disjoint W D := Finset.disjoint_left.mpr fun x hx hxD =>
    (Finset.mem_sdiff.mp (hD hxD)).2 hx
  exact ⟨W ∪ D, Finset.subset_union_left, by rw [Finset.card_union_of_disjoint hdis, hDcard]; omega⟩

/-- Every completion of a terminal Equal Shares outcome satisfies full EJR.
The uncompleted outcome is already priceable. The theorem does not claim
priceability for arbitrary added candidates.

Source: Peters and Skowron, <https://arxiv.org/abs/1911.11747v3>, Theorem 8 and Proposition 2. -/
theorem IsMESOutput.guarantees [Nonempty V] {A : V → Finset C} {k : ℕ} {W : Finset C}
    (h : IsMESOutput A k W) (hk : 1 ≤ k) (hkC : k ≤ Fintype.card C) :
    Priceable A W ∧ (∃ U, IsMESCompletion k W U) ∧
      ∀ U, IsMESCompletion k W U → ProvidesEJR A k U := by
  obtain ⟨hcard, hp⟩ := h.card_le_and_priceable hk hkC
  exact ⟨hp, exists_mesCompletion hcard hkC, fun _ hU => h.providesEJR.mono hU.1⟩

/-- No priceable set contains an elected candidate approved by nobody.
This obstruction applies even to a completion of a priceable short set.

Derived here from the zero-payment condition and strict positivity of the price.

Source: Peters and Skowron, <https://arxiv.org/abs/1911.11747v3>, §4.1. -/
theorem Priceable.exists_approver {A : V → Finset C} {W : Finset C}
    (h : Priceable A W) {c : C} (hc : c ∈ W) : ∃ i, c ∈ A i := by
  classical
  by_contra! hn
  obtain ⟨p, q, hp, _, _, happrove, hpaid, _, _⟩ := h
  have hh := hpaid c hc
  simp only [fun i => happrove i c (hn i), Finset.sum_const_zero] at hh
  exact hp.ne' hh.symm

end MathlibExt.GameTheory.SocialChoice.ApprovalCommittee
