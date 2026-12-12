/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.TradingNetwork.Basic
public import MathlibExt.GameTheory.Matching.Contracts.Stability
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.FixedPoints

/-!
# Chain-stable networks of acyclic trading networks

This module proves Ostrovsky's (2008) results on chain stability in acyclic trading networks whose
choice functions are fully substitutable. The chain-stable networks are exactly the networks
`F(n)` of the fixed points `n` of a monotone map `T` on pre-networks; the fixed points form a
complete lattice; and its lowest and highest elements give the chain-stable networks that the
suppliers of basic inputs and the consumers of final outputs like best.

## Main results

* `chainStable_fixedPoints`: Ostrovsky's Lemmas 1–3 and Theorems 1–2, without the uniqueness
  in Lemma 1.

## Implementation notes

A chain is a function `c : ℕ → X` with a length `m ≥ 1`, and it blocks a network when every agent
chooses all of its contracts in the chain from them together with its contracts in the network.
In an acyclic network an agent takes part in at most two contracts of a chain, consecutive ones
(`image_inter_contracts_buyer` and its neighbours), so this agrees with Ostrovsky's chain blocks.

A pre-network `(D, U)` lists the contracts with an arrow from the seller to the buyer and those
with an arrow from the buyer to the seller. Pre-networks are main's `Contracts.Market.Offers X`,
the pairs `Finset X × (Finset X)ᵒᵈ` ordered by `D` increasing and `U` decreasing.

Ostrovsky's proof that every chain-stable network comes from a fixed point iterates `T` from the
pre-network with both arrows of every contract of the network. A contract with an arrow at some
stage but outside the network starts a chain, grown one contract per stage back
(`grow_step`, `grow`), and two such chains would block the network (`mem_of_arrows`). The chains
grown towards the suppliers come from the reversed network, which exchanges sellers and buyers.

## References

* M. Ostrovsky, *Stability in supply chain networks*, American Economic Review 98(3) (2008),
  897–923, Sections I.B, II and III and Appendix A.
  <https://web.stanford.edu/~ost/papers/chains.pdf>
-/

@[expose] public section

namespace MathlibExt.GameTheory.Matching.TradingNetwork

open Finset OrderDual
open MathlibExt.GameTheory.Matching.Contracts.Market (Offers)

namespace AcyclicTradingNetwork

variable {I X : Type*} [Fintype I] [Fintype X] [DecidableEq I] [DecidableEq X]
  (N : AcyclicTradingNetwork I X)

/-! ### Chain stability -/

/- Individual rationality of a set `A` of contracts: every agent chooses all its contracts in `A`
from them. -/
def IsIndividuallyRational (A : Finset X) : Prop :=
  ∀ i, N.choice i (A ∩ N.contracts i) = A ∩ N.contracts i

/- A chain `c 0, …, c (m - 1)` blocks `A`: the buyer of each contract is the seller of the next, no
contract of the chain is in `A`, and every agent chooses all its contracts of the chain from them
together with its contracts in `A`. -/
def IsBlockingChain (A : Finset X) (m : ℕ) (c : ℕ → X) : Prop :=
  1 ≤ m ∧ (∀ k, k + 1 < m → N.buyer (c k) = N.seller (c (k + 1))) ∧ (∀ k < m, c k ∉ A) ∧
    ∀ i, (range m).image c ∩ N.contracts i ⊆
      N.choice i (A ∩ N.contracts i ∪ (range m).image c ∩ N.contracts i)

/- Chain stability: individually rational with no blocking chain. -/
def IsChainStable (A : Finset X) : Prop :=
  N.IsIndividuallyRational A ∧ ∀ m c, ¬ N.IsBlockingChain A m c

/-! ### Pre-networks and Ostrovsky's map -/

/- A pre-network `(D, U) : Offers X`: `D` holds the contracts whose arrow from the seller to the
buyer is present and `U` those whose arrow from the buyer to the seller is present. Pre-networks
are ordered by `D` increasing and `U` decreasing. -/

/- The contracts attached to the arrows of `p` pointing to agent `i`: the arrows from sellers to
`i` as a buyer and the arrows from buyers to `i` as a seller. -/
def offersTo (p : Offers X) (i : I) : Finset X :=
  p.1.filter (fun x ↦ N.buyer x = i) ∪ (ofDual p.2).filter (fun x ↦ N.seller x = i)

/- Ostrovsky's map `T`: an arrow is kept when its origin chooses its contract from the contracts
of the arrows pointing to the origin together with that contract. -/
def step (p : Offers X) : Offers X :=
  (univ.filter (fun x ↦ x ∈ N.choice (N.seller x) (N.offersTo p (N.seller x) ∪ {x})),
    toDual (univ.filter (fun x ↦ x ∈ N.choice (N.buyer x) (N.offersTo p (N.buyer x) ∪ {x}))))

/- Ostrovsky's map `F`: the contracts with both arrows. -/
def network (p : Offers X) : Finset X := p.1 ∩ ofDual p.2

variable {N}

theorem mem_offersTo {p : Offers X} {i : I} {x : X} :
    x ∈ N.offersTo p i ↔ (x ∈ p.1 ∧ N.buyer x = i) ∨ (x ∈ ofDual p.2 ∧ N.seller x = i) := by
  simp [offersTo]

theorem offersTo_subset_contracts (p : Offers X) (i : I) : N.offersTo p i ⊆ N.contracts i := by
  intro x hx
  rw [mem_offersTo] at hx
  rw [mem_contracts]
  rcases hx with h | h
  · exact Or.inr h.2
  · exact Or.inl h.2

theorem mem_step_fst {p : Offers X} {x : X} :
    x ∈ (N.step p).1 ↔ x ∈ N.choice (N.seller x) (N.offersTo p (N.seller x) ∪ {x}) := by
  simp [step]

theorem mem_step_snd {p : Offers X} {x : X} :
    x ∈ ofDual (N.step p).2 ↔ x ∈ N.choice (N.buyer x) (N.offersTo p (N.buyer x) ∪ {x}) := by
  simp [step]

omit [Fintype X] in
theorem mem_network {p : Offers X} {x : X} :
    x ∈ network p ↔ x ∈ p.1 ∧ x ∈ ofDual p.2 := by
  simp [network]

/- The offers to `i` split into its buy contracts with an arrow from the seller and its sell
contracts with an arrow from the buyer. -/
theorem offersTo_eq (p : Offers X) (i : I) :
    N.offersTo p i = p.1 ∩ N.buys i ∪ ofDual p.2 ∩ N.sells i := by
  ext x
  simp [mem_offersTo, mem_buys, mem_sells]

/-! ### Ostrovsky's Lemma 2: the map is monotone -/

theorem step_mono : Monotone N.step := by
  intro p q hpq
  obtain ⟨h1, h2⟩ := hpq
  change p.1 ⊆ q.1 at h1
  change ofDual q.2 ⊆ ofDual p.2 at h2
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · -- An arrow from the seller: same-side substitutes, then cross-side complements.
    rw [mem_step_fst] at hx ⊢
    set a := N.seller x
    have hxs : x ∈ N.sells a := mem_sells.2 rfl
    have hfs := N.fullSubstitutability' a (Yb := p.1 ∩ N.buys a) (Ybt := q.1 ∩ N.buys a)
      (Ys := ofDual q.2 ∩ N.sells a ∪ {x}) (Yst := ofDual p.2 ∩ N.sells a ∪ {x})
      (inter_subset_inter_right h1) inter_subset_right
      (union_subset_union (inter_subset_inter_right h2) subset_rfl)
      (union_subset inter_subset_right (singleton_subset_iff.2 hxs))
    have e1 : N.offersTo p a ∪ {x} = p.1 ∩ N.buys a ∪ (ofDual p.2 ∩ N.sells a ∪ {x}) := by
      rw [offersTo_eq, union_assoc]
    have e2 : N.offersTo q a ∪ {x} = q.1 ∩ N.buys a ∪ (ofDual q.2 ∩ N.sells a ∪ {x}) := by
      rw [offersTo_eq, union_assoc]
    rw [e1] at hx
    rw [e2]
    have hx1 : x ∈ N.choice a (p.1 ∩ N.buys a ∪ (ofDual q.2 ∩ N.sells a ∪ {x})) ∩ N.sells a :=
      hfs.2.1 (mem_inter.2 ⟨mem_inter.2 ⟨hx, hxs⟩, mem_union_right _ (mem_singleton_self x)⟩)
    exact (mem_inter.1 (hfs.2.2.1 hx1)).1
  · -- An arrow from the buyer: same-side substitutes, then cross-side complements.
    change x ∈ ofDual (N.step q).2 at hx
    change x ∈ ofDual (N.step p).2
    rw [mem_step_snd] at hx ⊢
    set b := N.buyer x
    have hxb : x ∈ N.buys b := mem_buys.2 rfl
    have hfs := N.fullSubstitutability' b (Yb := p.1 ∩ N.buys b ∪ {x})
      (Ybt := q.1 ∩ N.buys b ∪ {x}) (Ys := ofDual q.2 ∩ N.sells b)
      (Yst := ofDual p.2 ∩ N.sells b)
      (union_subset_union (inter_subset_inter_right h1) subset_rfl)
      (union_subset inter_subset_right (singleton_subset_iff.2 hxb))
      (inter_subset_inter_right h2) inter_subset_right
    have e1 : N.offersTo q b ∪ {x} = q.1 ∩ N.buys b ∪ {x} ∪ ofDual q.2 ∩ N.sells b := by
      rw [offersTo_eq, union_right_comm]
    have e2 : N.offersTo p b ∪ {x} = p.1 ∩ N.buys b ∪ {x} ∪ ofDual p.2 ∩ N.sells b := by
      rw [offersTo_eq, union_right_comm]
    rw [e1] at hx
    rw [e2]
    have hx1 : x ∈ N.choice b (p.1 ∩ N.buys b ∪ {x} ∪ ofDual q.2 ∩ N.sells b) ∩ N.buys b :=
      hfs.1 (mem_inter.2 ⟨mem_inter.2 ⟨hx, hxb⟩, mem_union_right _ (mem_singleton_self x)⟩)
    exact (mem_inter.1 (hfs.2.2.2 hx1)).1

/-! ### Chains in an acyclic network -/

section Chains

variable {m : ℕ} {c : ℕ → X}

-- Along a chain, the seller of an earlier contract reaches the buyer of a later one.
private theorem transGen_seller_buyer (hc : ∀ k, k + 1 < m → N.buyer (c k) = N.seller (c (k + 1)))
    {i j : ℕ} (hij : i ≤ j) (hj : j < m) :
    Relation.TransGen (fun a b ↦ ∃ x, N.seller x = a ∧ N.buyer x = b) (N.seller (c i))
      (N.buyer (c j)) := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact Relation.TransGen.single ⟨c 0, rfl, rfl⟩
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with hlt | hge
    · exact Relation.TransGen.tail (ih (by omega) (by omega))
        ⟨c (j + 1), (hc j (by omega)).symm, rfl⟩
    · obtain rfl : i = j + 1 := by omega
      exact Relation.TransGen.single ⟨c (j + 1), rfl, rfl⟩

-- The agent selling the first contract of a chain takes part only in that contract.
private theorem image_inter_contracts_seller_zero
    (hc : ∀ k, k + 1 < m → N.buyer (c k) = N.seller (c (k + 1))) (hm : 1 ≤ m) :
    (range m).image c ∩ N.contracts (N.seller (c 0)) = {c 0} := by
  ext x
  simp only [mem_inter, mem_image, mem_range, mem_contracts, mem_singleton]
  constructor
  · rintro ⟨⟨j, hj, rfl⟩, h⟩
    rcases h with h | h
    · rcases Nat.eq_zero_or_pos j with rfl | hpos
      · rfl
      · exfalso
        have := transGen_seller_buyer (N := N) hc (Nat.zero_le (j - 1)) (show j - 1 < m by omega)
        have hlink := hc (j - 1) (by omega)
        rw [show j - 1 + 1 = j by omega, h] at hlink
        rw [hlink] at this
        exact N.acyclic _ this
    · exfalso
      have := transGen_seller_buyer (N := N) hc (Nat.zero_le j) hj
      rw [h] at this
      exact N.acyclic _ this
  · rintro rfl
    exact ⟨⟨0, by omega, rfl⟩, Or.inl rfl⟩

-- The agent buying the contract `k` and selling the contract `k + 1` of a chain takes part only
-- in these two contracts.
private theorem image_inter_contracts_buyer
    (hc : ∀ k, k + 1 < m → N.buyer (c k) = N.seller (c (k + 1))) {k : ℕ} (hk : k + 1 < m) :
    (range m).image c ∩ N.contracts (N.buyer (c k)) = {c k, c (k + 1)} := by
  ext x
  simp only [mem_inter, mem_image, mem_range, mem_contracts, mem_insert, mem_singleton]
  constructor
  · rintro ⟨⟨j, hj, rfl⟩, h⟩
    rcases h with h | h
    · -- `c j` is sold by the buyer of `c k`: `j = k + 1`.
      rcases Nat.lt_or_ge k j with hkj | hjk
      · rcases Nat.lt_or_ge (k + 1) j with hlt | hle
        · exfalso
          have := transGen_seller_buyer (N := N) hc (show k + 1 ≤ j - 1 by omega)
            (show j - 1 < m by omega)
          have hlink := hc (j - 1) (by omega)
          rw [show j - 1 + 1 = j by omega, h] at hlink
          rw [hlink, ← hc k hk] at this
          exact N.acyclic _ this
        · obtain rfl : j = k + 1 := by omega
          exact Or.inr rfl
      · exfalso
        have := transGen_seller_buyer (N := N) hc hjk (by omega)
        rw [h] at this
        exact N.acyclic _ this
    · -- `c j` is bought by the buyer of `c k`: `j = k`.
      rcases lt_trichotomy j k with hlt | rfl | hgt
      · exfalso
        have := transGen_seller_buyer (N := N) hc (show j + 1 ≤ k by omega) (by omega)
        rw [← hc j (by omega), h] at this
        exact N.acyclic _ this
      · exact Or.inl rfl
      · exfalso
        have := transGen_seller_buyer (N := N) hc (show k + 1 ≤ j by omega) hj
        rw [← hc k hk, h] at this
        exact N.acyclic _ this
  · rintro (rfl | rfl)
    · exact ⟨⟨k, by omega, rfl⟩, Or.inr rfl⟩
    · exact ⟨⟨k + 1, hk, rfl⟩, Or.inl (hc k hk).symm⟩

-- The agent buying the last contract of a chain takes part only in that contract.
private theorem image_inter_contracts_buyer_last
    (hc : ∀ k, k + 1 < m → N.buyer (c k) = N.seller (c (k + 1))) (hm : 1 ≤ m) :
    (range m).image c ∩ N.contracts (N.buyer (c (m - 1))) = {c (m - 1)} := by
  ext x
  simp only [mem_inter, mem_image, mem_range, mem_contracts, mem_singleton]
  constructor
  · rintro ⟨⟨j, hj, rfl⟩, h⟩
    rcases h with h | h
    · exfalso
      have := transGen_seller_buyer (N := N) hc (show j ≤ m - 1 by omega) (by omega)
      rw [h] at this
      exact N.acyclic _ this
    · rcases Nat.lt_or_ge j (m - 1) with hlt | hge
      · exfalso
        have := transGen_seller_buyer (N := N) hc (show j + 1 ≤ m - 1 by omega) (by omega)
        rw [← hc j (by omega), h] at this
        exact N.acyclic _ this
      · obtain rfl : j = m - 1 := by omega
        rfl
  · rintro rfl
    exact ⟨⟨m - 1, by omega, rfl⟩, Or.inr rfl⟩

end Chains

/-! ### Ostrovsky's Lemma 1: a fixed point gives a chain-stable network -/

section FixedPoint

variable {p : Offers X}

-- At a fixed point, each agent's contracts in the network are its choice from its offers.
private theorem network_inter_contracts (hp : N.step p = p) (a : I) :
    network p ∩ N.contracts a = N.choice a (N.offersTo p a) := by
  have h1 : p.1 = (N.step p).1 := by rw [hp]
  have h2 : ofDual p.2 = ofDual (N.step p).2 := by rw [hp]
  have hins : ∀ x ∈ N.offersTo p a, N.offersTo p a ∪ {x} = N.offersTo p a := fun x hx ↦
    union_eq_left.2 (singleton_subset_iff.2 hx)
  ext x
  constructor
  · intro hx
    rw [mem_inter, mem_network, mem_contracts] at hx
    obtain ⟨⟨hx1, hx2⟩, hxa⟩ := hx
    rcases hxa with hs | hb
    · have hoff : x ∈ N.offersTo p a := mem_offersTo.2 (Or.inr ⟨hx2, hs⟩)
      rw [h1, mem_step_fst, hs, hins x hoff] at hx1
      exact hx1
    · have hoff : x ∈ N.offersTo p a := mem_offersTo.2 (Or.inl ⟨hx1, hb⟩)
      rw [h2, mem_step_snd, hb, hins x hoff] at hx2
      exact hx2
  · intro hx
    have hoff : x ∈ N.offersTo p a := N.choice_subset a _ hx
    refine mem_inter.2 ⟨?_, N.offersTo_subset_contracts p a hoff⟩
    rw [mem_network]
    rcases mem_offersTo.1 hoff with ⟨hx1, hb⟩ | ⟨hx2, hs⟩
    · refine ⟨hx1, ?_⟩
      rw [h2, mem_step_snd, hb, hins x hoff]
      exact hx
    · refine ⟨?_, hx2⟩
      rw [h1, mem_step_fst, hs, hins x hoff]
      exact hx

-- If an agent chooses a set `K` of contracts from them together with its contracts in the
-- network of a fixed point, `K` is not within the network, and `K` is offered except for `y`,
-- then the agent chooses `y` from its offers together with `y`.
private theorem mem_choice_offersTo_of_block (hp : N.step p = p) {a : I} {K : Finset X} {y z : X}
    (hK : K ⊆ N.choice a (network p ∩ N.contracts a ∪ K))
    (hKo : K ⊆ N.offersTo p a ∪ {y}) (hz : z ∈ K) (hzA : z ∉ network p) :
    y ∈ N.choice a (N.offersTo p a ∪ {y}) := by
  set O := N.offersTo p a
  by_contra hy
  have hsub : N.choice a (O ∪ {y}) ⊆ O := by
    intro w hw
    rcases mem_union.1 (N.choice_subset a _ hw) with h | h
    · exact h
    · rw [mem_singleton] at h
      exact absurd (h ▸ hw) hy
  have hA : network p ∩ N.contracts a = N.choice a (O ∪ {y}) := by
    rw [network_inter_contracts hp, N.choice_irc a hsub subset_union_left]
  have hAO : network p ∩ N.contracts a ⊆ O := by
    rw [network_inter_contracts hp]
    exact N.choice_subset a O
  have hirc : N.choice a (network p ∩ N.contracts a ∪ K) = N.choice a (O ∪ {y}) :=
    N.choice_irc a (hA ▸ subset_union_left) (union_subset (hAO.trans subset_union_left) hKo)
  have hzK := hK hz
  rw [hirc, ← hA] at hzK
  exact hzA (mem_inter.1 hzK).1

/- Ostrovsky's Lemma 1 (first part): the network of a fixed point of `T` is chain stable. -/
theorem isChainStable_network (hp : N.step p = p) : N.IsChainStable (network p) := by
  refine ⟨fun i ↦ ?_, fun m c hblock ↦ ?_⟩
  · rw [network_inter_contracts hp, N.choice_choice]
  obtain ⟨hm, hc, hcA, hK⟩ := hblock
  have h1 : p.1 = (N.step p).1 := by rw [hp]
  have h2 : ofDual p.2 = ofDual (N.step p).2 := by rw [hp]
  -- Every contract of the chain has its arrow from the seller.
  have hfwd : ∀ k < m, c k ∈ p.1 := by
    intro k hk
    induction k with
    | zero =>
      have hK0 := image_inter_contracts_seller_zero (N := N) hc hm
      have := mem_choice_offersTo_of_block hp (K := {c 0}) (y := c 0) (z := c 0)
        (by rw [← hK0]; exact hK _) (subset_union_right) (mem_singleton_self _) (hcA 0 hk)
      rw [h1, mem_step_fst]
      exact this
    | succ k ih =>
      have hKk := image_inter_contracts_buyer (N := N) hc hk
      have hck : c k ∈ N.offersTo p (N.buyer (c k)) :=
        mem_offersTo.2 (Or.inl ⟨ih (by omega), rfl⟩)
      have := mem_choice_offersTo_of_block hp (K := {c k, c (k + 1)}) (y := c (k + 1))
        (z := c (k + 1)) (by rw [← hKk]; exact hK _)
        (insert_subset (mem_union_left _ hck) subset_union_right) (by simp) (hcA _ hk)
      rw [hc k hk] at this
      rw [h1, mem_step_fst]
      exact this
  -- The last contract has its arrow from the buyer too, so it is in the network.
  have hKl := image_inter_contracts_buyer_last (N := N) hc hm
  have hlast := mem_choice_offersTo_of_block hp (K := {c (m - 1)}) (y := c (m - 1))
    (z := c (m - 1)) (by rw [← hKl]; exact hK _) subset_union_right (mem_singleton_self _)
    (hcA _ (by omega))
  have h2' : c (m - 1) ∈ ofDual p.2 := by
    rw [h2, mem_step_snd]
    exact hlast
  exact hcA (m - 1) (by omega) (mem_network.2 ⟨hfwd _ (by omega), h2'⟩)

end FixedPoint

/-! ### Weak preference and choice from larger sets -/

variable (N) in
/- Agent `i` weakly prefers `S` to `T`: `S` comes no later than `T` in its list of sets. -/
def WeaklyPrefers (i : I) (S T : Finset X) : Prop := (N.pref i).idxOf S ≤ (N.pref i).idxOf T

-- The agent's choice exists in its list: the empty set is listed.
private theorem exists_find?_eq_some (i : I) (T : Finset X) :
    ∃ B, (N.pref i).find? (fun A ↦ decide (A ⊆ T)) = some B := by
  have h0 : (∅ : Finset X) ∈ N.pref i := (N.mem_pref i ∅).2 (empty_subset _)
  cases hf : (N.pref i).find? (fun A ↦ decide (A ⊆ T)) with
  | none => exact absurd (List.find?_eq_none.1 hf ∅ h0) (by simp)
  | some B => exact ⟨B, rfl⟩

/- Choosing from a larger set is weakly better. -/
theorem weaklyPrefers_choice_of_subset (i : I) {S S' : Finset X} (h : S ⊆ S') :
    N.WeaklyPrefers i (N.choice i S') (N.choice i S) := by
  obtain ⟨B, hB⟩ := exists_find?_eq_some (N := N) i S
  obtain ⟨B', hB'⟩ := exists_find?_eq_some (N := N) i S'
  obtain ⟨hcB, hBS, l₁, l₂, hL, hl₁⟩ := Contracts.Market.rankedChoice_spec hB
  obtain ⟨hcB', hB'S, l₁', l₂', hL', hl₁'⟩ := Contracts.Market.rankedChoice_spec hB'
  unfold WeaklyPrefers choice
  rw [hcB, hcB']
  have hBl : B ∉ l₁ := fun hm ↦ hl₁ B hm hBS
  have hB'l : B' ∉ l₁' := fun hm ↦ hl₁' B' hm hB'S
  have hi : (N.pref i).idxOf B = l₁.length := by
    rw [hL, List.idxOf_append]
    simp [hBl]
  have hi' : (N.pref i).idxOf B' = l₁'.length := by
    rw [hL', List.idxOf_append]
    simp [hB'l]
  rw [hi, hi']
  by_contra hlt
  push Not at hlt
  have hget : (N.pref i)[l₁.length]'(by rw [hL]; simp) = B := by
    simp [hL]
  have hget' : (N.pref i)[l₁.length]'(by rw [hL]; simp) = l₁'[l₁.length] := by
    simp only [hL']
    rw [List.getElem_append_left hlt]
  have hmem : B ∈ l₁' := by
    rw [← hget, hget']
    exact List.getElem_mem _
  exact hl₁' B hmem (hBS.trans h)

/-! ### The fixed points of Ostrovsky's map -/

section Lattice

noncomputable local instance : CompleteLattice (Finset X) := Fintype.toCompleteLattice _

variable (N) in
/- Ostrovsky's map as a monotone map. -/
private def stepHom : Offers X →o Offers X := ⟨N.step, step_mono⟩

-- Every set of fixed points has a least fixed upper bound.
private theorem exists_isLeast_upperBounds (S : Set (Offers X))
    (hS : ∀ p ∈ S, N.step p = p) :
    ∃ q, N.step q = q ∧ IsLeast (upperBounds S ∩ {p | N.step p = p}) q := by
  have hu : sSup S ≤ N.stepHom (sSup S) := sSup_le fun p hp ↦ by
    rw [← hS p hp]
    exact step_mono (show p ≤ sSup S from le_sSup hp)
  set q := N.stepHom.nextFixed (sSup S) hu
  refine ⟨q, q.2, ⟨⟨fun p hp ↦ (le_sSup hp).trans (N.stepHom.le_nextFixed hu), q.2⟩, ?_⟩⟩
  rintro r ⟨hr, hrf⟩
  exact N.stepHom.nextFixed_le hu (y := ⟨r, hrf⟩) (sSup_le hr)

-- Every set of fixed points has a greatest fixed lower bound.
private theorem exists_isGreatest_lowerBounds (S : Set (Offers X))
    (hS : ∀ p ∈ S, N.step p = p) :
    ∃ q, N.step q = q ∧ IsGreatest (lowerBounds S ∩ {p | N.step p = p}) q := by
  have hu : N.stepHom (sInf S) ≤ sInf S := le_sInf fun p hp ↦ by
    rw [← hS p hp]
    exact step_mono (show sInf S ≤ p from sInf_le hp)
  set q := N.stepHom.prevFixed (sInf S) hu
  refine ⟨q, q.2, ⟨⟨fun p hp ↦ (N.stepHom.prevFixed_le hu).trans (sInf_le hp), q.2⟩, ?_⟩⟩
  rintro r ⟨hr, hrf⟩
  exact N.stepHom.le_prevFixed hu (y := ⟨r, hrf⟩) (le_sInf hr)

end Lattice

/-! ### The reversed network -/

section Reverse

variable (N) in
/- The network with the seller and the buyer of every contract exchanged. -/
private def reverse : AcyclicTradingNetwork I X where
  seller := N.buyer
  buyer := N.seller
  seller_ne_buyer x := (N.seller_ne_buyer x).symm
  acyclic i h := by
    have key : ∀ a b, Relation.TransGen (fun a b ↦ ∃ x, N.buyer x = a ∧ N.seller x = b) a b →
        Relation.TransGen (fun a b ↦ ∃ x, N.seller x = a ∧ N.buyer x = b) b a := by
      intro a b hab
      induction hab with
      | single h =>
        obtain ⟨x, h1, h2⟩ := h
        exact .single ⟨x, h2, h1⟩
      | tail _ h ih =>
        obtain ⟨x, h1, h2⟩ := h
        exact .head ⟨x, h2, h1⟩ ih
    exact N.acyclic i (key i i h)
  pref := N.pref
  pref_nodup := N.pref_nodup
  mem_pref i Y := by
    rw [N.mem_pref]
    simp only [or_comm]
  fullSubstitutability i Yb Ybt Ys Yst h1 h2 h3 h4 := by
    obtain ⟨c1, c2, c3, c4⟩ := N.fullSubstitutability i Ys Yst Yb Ybt h3 h4 h1 h2
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [union_comm] using c2
    · simpa only [union_comm] using c1
    · simpa only [union_comm] using c4
    · simpa only [union_comm] using c3

@[simp] private theorem reverse_seller : N.reverse.seller = N.buyer := rfl

@[simp] private theorem reverse_buyer : N.reverse.buyer = N.seller := rfl

@[simp] private theorem reverse_choice : N.reverse.choice = N.choice := rfl

private theorem reverse_reverse : N.reverse.reverse = N := rfl

@[simp] private theorem reverse_contracts (i : I) : N.reverse.contracts i = N.contracts i := by
  ext x
  simp only [mem_contracts, reverse_seller, reverse_buyer, or_comm]

/- Exchanging the two kinds of arrows of a pre-network. -/
private def swap (p : Offers X) : Offers X := (ofDual p.2, toDual p.1)

private theorem reverse_offersTo (p : Offers X) (i : I) :
    N.reverse.offersTo (swap p) i = N.offersTo p i := by
  ext x
  simp only [mem_offersTo, swap, reverse_seller, reverse_buyer, ofDual_toDual]
  tauto

private theorem reverse_step (p : Offers X) : N.reverse.step (swap p) = swap (N.step p) := by
  refine Prod.ext ?_ ?_
  · ext x
    change x ∈ (N.reverse.step (swap p)).1 ↔ x ∈ ofDual (N.step p).2
    rw [mem_step_fst, mem_step_snd, reverse_offersTo, reverse_seller, reverse_choice]
  · ext x
    change x ∈ ofDual (N.reverse.step (swap p)).2 ↔ x ∈ (N.step p).1
    rw [mem_step_snd, mem_step_fst, reverse_offersTo, reverse_buyer, reverse_choice]

omit [Fintype X] in
private theorem network_swap (p : Offers X) : network (swap p) = network p := by
  simp [network, swap, inter_comm]

private theorem isChainStable_reverse_of {A : Finset X} (hA : N.IsChainStable A) :
    N.reverse.IsChainStable A := by
  refine ⟨fun i ↦ ?_, fun m c hblock ↦ ?_⟩
  · rw [reverse_contracts, reverse_choice]
    exact hA.1 i
  obtain ⟨hm, hc, hcA, hK⟩ := hblock
  have himage : (range m).image (fun k ↦ c (m - 1 - k)) = (range m).image c := by
    ext x
    simp only [mem_image, mem_range]
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨m - 1 - k, by omega, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨m - 1 - k, by omega, by rw [show m - 1 - (m - 1 - k) = k by omega]⟩
  refine hA.2 m (fun k ↦ c (m - 1 - k)) ⟨hm, fun k hk ↦ ?_, fun k hk ↦ hcA _ (by omega),
    fun i ↦ ?_⟩
  · have := hc (m - 1 - (k + 1)) (by omega)
    rw [show m - 1 - (k + 1) + 1 = m - 1 - k by omega] at this
    exact this.symm
  · rw [himage]
    simpa only [reverse_contracts, reverse_choice] using hK i

private theorem isChainStable_reverse {A : Finset X} :
    N.reverse.IsChainStable A ↔ N.IsChainStable A :=
  ⟨fun h ↦ by simpa only [reverse_reverse] using isChainStable_reverse_of h,
    isChainStable_reverse_of⟩

end Reverse

/-! ### Ostrovsky's Lemma 1: every chain-stable network comes from a fixed point -/

section Converse

variable {A : Finset X}

variable (N) in
/- Ostrovsky's iterates `T^k (G(A))`, starting from both arrows of every contract in `A`. -/
private def iter (A : Finset X) (k : ℕ) : Offers X := N.step^[k] (A, toDual A)

private theorem iter_zero : N.iter A 0 = (A, toDual A) := rfl

private theorem iter_succ (k : ℕ) : N.iter A (k + 1) = N.step (N.iter A k) :=
  Function.iterate_succ_apply' _ _ _

private theorem reverse_iter (k : ℕ) : N.reverse.iter A k = swap (N.iter A k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iter_succ, iter_succ, ih, reverse_step]

private theorem offersTo_iter_zero (o : I) : N.offersTo (N.iter A 0) o = A ∩ N.contracts o := by
  rw [iter_zero, offersTo_eq, contracts_eq_buys_union_sells, inter_union_distrib_left]
  rfl

-- One step of growing a blocking chain downstream (Ostrovsky's proof of Lemma 1): an agent `o`
-- that buys `y` and keeps the arrow from itself, but does not choose `y` from its contracts in
-- `A` together with `y`, sells a contract `z ∉ A` with an arrow to `o`, and chooses both.
private theorem grow_step {q : Offers X} {o : I} {y : X}
    (hAq1 : A ⊆ q.1) (hAq2 : A ⊆ ofDual q.2)
    (hq : ∀ z, N.seller z = o → z ∈ N.choice o (A ∩ N.contracts o ∪ {z}) → z ∈ ofDual q.2 →
      z ∈ A)
    (hyb : N.buyer y = o) (hy : y ∈ N.choice o (N.offersTo q o ∪ {y}))
    (hstop : y ∉ N.choice o (A ∩ N.contracts o ∪ {y})) :
    ∃ z, z ∈ ofDual q.2 ∧ N.seller z = o ∧ z ∉ A ∧
      {y, z} ⊆ N.choice o (A ∩ N.contracts o ∪ {y, z}) := by
  set U := q.1 ∩ N.buys o
  set D := ofDual q.2 ∩ N.sells o
  set Ab := A ∩ N.buys o
  set As := A ∩ N.sells o
  have hyB : y ∈ N.buys o := mem_buys.2 hyb
  have hAo : A ∩ N.contracts o = Ab ∪ As := by
    rw [contracts_eq_buys_union_sells, inter_union_distrib_left]
  have hAsD : As ⊆ D := inter_subset_inter_right hAq2
  have hAbU : Ab ⊆ U := inter_subset_inter_right hAq1
  -- Same-side substitutes: `y` is still chosen when the other purchases shrink to those in `A`.
  have h2 : y ∈ N.choice o (Ab ∪ {y} ∪ D) := by
    have hfs := N.fullSubstitutability' o (Yb := Ab ∪ {y}) (Ybt := U ∪ {y}) (Ys := D) (Yst := D)
      (union_subset_union hAbU subset_rfl)
      (union_subset inter_subset_right (singleton_subset_iff.2 hyB)) subset_rfl
      inter_subset_right
    have hmenu : N.offersTo q o ∪ {y} = U ∪ {y} ∪ D := by
      rw [offersTo_eq]
      ext w
      simp only [mem_union, mem_singleton, U, D]
      tauto
    rw [hmenu] at hy
    exact (mem_inter.1 (hfs.1 (mem_inter.2 ⟨mem_inter.2 ⟨hy, hyB⟩, by simp⟩))).1
  -- Some sale `z` with an arrow to `o` but not in `A` is chosen alongside `y`.
  obtain ⟨z, hzD, hzA, hz⟩ :
      ∃ z ∈ D, z ∉ A ∧ z ∈ N.choice o (A ∩ N.contracts o ∪ {y, z}) := by
    by_contra hnone
    push Not at hnone
    have hrej : ∀ z ∈ D, z ∉ A → z ∉ N.choice o (Ab ∪ {y} ∪ D) := by
      intro z hzD hzA hzc
      have hzS : z ∈ N.sells o := (mem_inter.1 hzD).2
      have hfs := N.fullSubstitutability' o (Yb := Ab ∪ {y}) (Ybt := Ab ∪ {y})
        (Ys := As ∪ {z}) (Yst := D) subset_rfl
        (union_subset inter_subset_right (singleton_subset_iff.2 hyB))
        (union_subset hAsD (singleton_subset_iff.2 hzD)) inter_subset_right
      have := (mem_inter.1 (hfs.2.1 (mem_inter.2 ⟨mem_inter.2 ⟨hzc, hzS⟩, by simp⟩))).1
      have hmenu : Ab ∪ {y} ∪ (As ∪ {z}) = A ∩ N.contracts o ∪ {y, z} := by
        rw [hAo]
        ext w
        simp only [mem_union, mem_singleton, mem_insert]
        tauto
      rw [hmenu] at this
      exact hnone z hzD hzA this
    have hsub : N.choice o (Ab ∪ {y} ∪ D) ⊆ A ∩ N.contracts o ∪ {y} := by
      intro w hw
      have hw' := N.choice_subset o _ hw
      rw [hAo]
      simp only [mem_union, mem_singleton] at hw' ⊢
      rcases hw' with (hwAb | rfl) | hwD
      · exact Or.inl (Or.inl hwAb)
      · exact Or.inr rfl
      · by_cases hwA : w ∈ A
        · exact Or.inl (Or.inr (mem_inter.2 ⟨hwA, (mem_inter.1 hwD).2⟩))
        · exact absurd hw (hrej w hwD hwA)
    have hle : A ∩ N.contracts o ∪ {y} ⊆ Ab ∪ {y} ∪ D := by
      rw [hAo]
      intro w
      simp only [mem_union, mem_singleton]
      rintro ((h | h) | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr (hAsD h)
      · exact Or.inl (Or.inr h)
    rw [← N.choice_irc o hsub hle] at h2
    exact hstop h2
  -- And `y` is chosen alongside `z`, or `z` would have both arrows.
  have hzS : N.seller z = o := mem_sells.1 (mem_inter.1 hzD).2
  have hyc : y ∈ N.choice o (A ∩ N.contracts o ∪ {y, z}) := by
    by_contra hyc
    have hsub : N.choice o (A ∩ N.contracts o ∪ {y, z}) ⊆ A ∩ N.contracts o ∪ {z} := by
      intro w hw
      have hw' := N.choice_subset o _ hw
      simp only [mem_union, mem_insert, mem_singleton] at hw' ⊢
      rcases hw' with h | rfl | rfl
      · exact Or.inl h
      · exact absurd hw hyc
      · exact Or.inr rfl
    have hle : A ∩ N.contracts o ∪ {z} ⊆ A ∩ N.contracts o ∪ {y, z} := by
      intro w
      simp only [mem_union, mem_insert, mem_singleton]
      tauto
    have hz' : z ∈ N.choice o (A ∩ N.contracts o ∪ {z}) := by
      rw [N.choice_irc o hsub hle]
      exact hz
    exact hzA (hq z hzS hz' (mem_inter.1 hzD).1)
  exact ⟨z, (mem_inter.1 hzD).1, hzS, hzA, insert_subset hyc (singleton_subset_iff.2 hz)⟩

-- Growing a blocking chain downstream from an arrow from a buyer, as long as both sets of arrows
-- of the iterates up to `k` grow by inclusion and their networks lie within `A`.
private theorem grow {k : ℕ}
    (hsub : ∀ j < k, (N.iter A j).1 ⊆ (N.iter A (j + 1)).1 ∧
      ofDual (N.iter A j).2 ⊆ ofDual (N.iter A (j + 1)).2)
    (hnet : ∀ j ≤ k, network (N.iter A j) ⊆ A) :
    ∀ j ≤ k + 1, ∀ y, y ∈ ofDual (N.iter A j).2 → y ∉ A →
      ∃ t, ∃ d : ℕ → X, d 0 = y ∧ (∀ i < t, N.buyer (d i) = N.seller (d (i + 1))) ∧
        (∀ i ≤ t, d i ∉ A) ∧
        (∀ i < t, {d i, d (i + 1)} ⊆
          N.choice (N.buyer (d i)) (A ∩ N.contracts (N.buyer (d i)) ∪ {d i, d (i + 1)})) ∧
        d t ∈ N.choice (N.buyer (d t)) (A ∩ N.contracts (N.buyer (d t)) ∪ {d t}) := by
  have hmono : ∀ i j, i ≤ j → j ≤ k → (N.iter A i).1 ⊆ (N.iter A j).1 ∧
      ofDual (N.iter A i).2 ⊆ ofDual (N.iter A j).2 := by
    intro i j hij hjk
    induction j with
    | zero =>
      obtain rfl : i = 0 := by omega
      exact ⟨subset_rfl, subset_rfl⟩
    | succ j ih =>
      rcases Nat.lt_or_ge i (j + 1) with h | h
      · obtain ⟨h1, h2⟩ := ih (by omega) (by omega)
        obtain ⟨h3, h4⟩ := hsub j (by omega)
        exact ⟨h1.trans h3, h2.trans h4⟩
      · obtain rfl : i = j + 1 := by omega
        exact ⟨subset_rfl, subset_rfl⟩
  intro j
  induction j with
  | zero =>
    intro _ y hy hyA
    rw [iter_zero] at hy
    exact absurd hy hyA
  | succ j ih =>
    intro hj y hy hyA
    rw [iter_succ, mem_step_snd] at hy
    by_cases hstop : y ∈ N.choice (N.buyer y) (A ∩ N.contracts (N.buyer y) ∪ {y})
    · exact ⟨0, fun _ ↦ y, rfl, fun i hi ↦ absurd hi (Nat.not_lt_zero _), fun _ _ ↦ hyA,
        fun i hi ↦ absurd hi (Nat.not_lt_zero _), hstop⟩
    have h0j := hmono 0 j (Nat.zero_le _) (by omega)
    rw [iter_zero] at h0j
    have hq : ∀ z, N.seller z = N.buyer y →
        z ∈ N.choice (N.buyer y) (A ∩ N.contracts (N.buyer y) ∪ {z}) →
        z ∈ ofDual (N.iter A j).2 → z ∈ A := by
      intro z hzs hz hzq
      rcases Nat.eq_zero_or_pos j with rfl | hpos
      · rw [iter_zero] at hzq
        exact hzq
      · have hz1 : z ∈ (N.iter A 1).1 := by
          rw [iter_succ, mem_step_fst, hzs, offersTo_iter_zero]
          exact hz
        exact hnet j (by omega) (mem_network.2 ⟨(hmono 1 j hpos (by omega)).1 hz1, hzq⟩)
    obtain ⟨z, hzq, hzs, hzA, hyz⟩ := grow_step h0j.1 h0j.2 hq rfl hy hstop
    obtain ⟨t, d, hd0, hlink, hdA, hpair, hlast⟩ := ih (by omega) z hzq hzA
    refine ⟨t + 1, fun | 0 => y | i + 1 => d i, rfl, ?_, ?_, ?_, hlast⟩
    · rintro (_ | i) hi
      · change N.buyer y = N.seller (d 0)
        rw [hd0, hzs]
      · exact hlink i (by omega)
    · rintro (_ | i) hi
      · exact hyA
      · exact hdA i (by omega)
    · rintro (_ | i) hi
      · change {y, d 0} ⊆ N.choice (N.buyer y) (A ∩ N.contracts (N.buyer y) ∪ {y, d 0})
        rw [hd0]
        exact hyz
      · exact hpair i (by omega)

-- A chain whose agents each choose their contracts of the chain blocks `A`.
private theorem isBlockingChain_of_local {m : ℕ} {c : ℕ → X} (hm : 1 ≤ m)
    (hc : ∀ k, k + 1 < m → N.buyer (c k) = N.seller (c (k + 1))) (hcA : ∀ k < m, c k ∉ A)
    (hfirst : c 0 ∈ N.choice (N.seller (c 0)) (A ∩ N.contracts (N.seller (c 0)) ∪ {c 0}))
    (hpair : ∀ k, k + 1 < m → {c k, c (k + 1)} ⊆
      N.choice (N.buyer (c k)) (A ∩ N.contracts (N.buyer (c k)) ∪ {c k, c (k + 1)}))
    (hlast : c (m - 1) ∈
      N.choice (N.buyer (c (m - 1))) (A ∩ N.contracts (N.buyer (c (m - 1))) ∪ {c (m - 1)})) :
    N.IsBlockingChain A m c := by
  refine ⟨hm, hc, hcA, fun a ↦ ?_⟩
  rcases ((range m).image c ∩ N.contracts a).eq_empty_or_nonempty with he | ⟨w, hw⟩
  · rw [he]
    exact empty_subset _
  obtain ⟨hwi, hwa⟩ := mem_inter.1 hw
  obtain ⟨i, hi, rfl⟩ := mem_image.1 hwi
  rw [mem_range] at hi
  rcases mem_contracts.1 hwa with hs | hb
  · rcases Nat.eq_zero_or_pos i with rfl | hpos
    · subst hs
      rw [image_inter_contracts_seller_zero hc hm]
      exact singleton_subset_iff.2 hfirst
    · have hb' : N.buyer (c (i - 1)) = a := by
        rw [hc (i - 1) (by omega), show i - 1 + 1 = i by omega, hs]
      subst hb'
      rw [image_inter_contracts_buyer hc (show i - 1 + 1 < m by omega)]
      exact hpair _ (by omega)
  · rcases Nat.lt_or_ge (i + 1) m with hlt | hge
    · subst hb
      rw [image_inter_contracts_buyer hc hlt]
      exact hpair i hlt
    · obtain rfl : i = m - 1 := by omega
      subst hb
      rw [image_inter_contracts_buyer_last hc hm]
      exact singleton_subset_iff.2 hlast

private theorem reverse_sub {k : ℕ}
    (hsub : ∀ j < k, (N.iter A j).1 ⊆ (N.iter A (j + 1)).1 ∧
      ofDual (N.iter A j).2 ⊆ ofDual (N.iter A (j + 1)).2) :
    ∀ j < k, (N.reverse.iter A j).1 ⊆ (N.reverse.iter A (j + 1)).1 ∧
      ofDual (N.reverse.iter A j).2 ⊆ ofDual (N.reverse.iter A (j + 1)).2 := by
  intro j hj
  rw [reverse_iter, reverse_iter]
  exact ⟨(hsub j hj).2, (hsub j hj).1⟩

private theorem reverse_net {k : ℕ} (hnet : ∀ j ≤ k, network (N.iter A j) ⊆ A) :
    ∀ j ≤ k, network (N.reverse.iter A j) ⊆ A := by
  intro j hj
  rw [reverse_iter, network_swap]
  exact hnet j hj

-- A contract with an arrow from its seller and an arrow from its buyer in iterates up to `k + 1`
-- is in `A`: otherwise the two grown chains together would block `A`.
private theorem mem_of_arrows (hA : N.IsChainStable A) {k : ℕ}
    (hsub : ∀ j < k, (N.iter A j).1 ⊆ (N.iter A (j + 1)).1 ∧
      ofDual (N.iter A j).2 ⊆ ofDual (N.iter A (j + 1)).2)
    (hnet : ∀ j ≤ k, network (N.iter A j) ⊆ A) {j j' : ℕ} (hj : j ≤ k + 1) (hj' : j' ≤ k + 1)
    {y : X} (hy1 : y ∈ (N.iter A j').1) (hy2 : y ∈ ofDual (N.iter A j).2) : y ∈ A := by
  by_contra hyA
  obtain ⟨t, d, hd0, hlink, hdA, hpair, hlast⟩ := grow hsub hnet j hj y hy2 hyA
  have hy1' : y ∈ ofDual (N.reverse.iter A j').2 := by
    rw [reverse_iter]
    exact hy1
  obtain ⟨u, e, he0, helink, heA, hepair, helast⟩ :=
    grow (N := N.reverse) (reverse_sub hsub) (reverse_net hnet) j' hj' y hy1' hyA
  simp only [reverse_seller, reverse_buyer, reverse_choice, reverse_contracts] at helink hepair
  simp only [reverse_buyer, reverse_choice, reverse_contracts] at helast
  refine hA.2 (u + t + 1) (fun i ↦ if i < u then e (u - i) else d (i - u))
    (isBlockingChain_of_local (by omega) (fun i hi ↦ ?_) (fun i hi ↦ ?_) ?_ (fun i hi ↦ ?_) ?_)
  · -- links
    rcases Nat.lt_or_ge (i + 1) u with h1 | h1
    · simp only [h1, (show i < u by omega), ↓reduceIte]
      have := helink (u - i - 1) (by omega)
      rw [show u - i - 1 + 1 = u - i by omega] at this
      rw [show u - (i + 1) = u - i - 1 by omega]
      exact this.symm
    · rcases Nat.lt_or_ge i u with h2 | h2
      · obtain rfl : u = i + 1 := by omega
        simp only [h2, lt_self_iff_false, ↓reduceIte, Nat.sub_self, hd0]
        have := helink 0 (by omega)
        rw [he0] at this
        rw [show i + 1 - i = 1 by omega]
        exact this.symm
      · simp only [(show ¬ i < u by omega), (show ¬ i + 1 < u by omega), ↓reduceIte]
        have := hlink (i - u) (by omega)
        rw [show i - u + 1 = i + 1 - u by omega] at this
        exact this
  · -- outside `A`
    by_cases h : i < u
    · simp only [h, ↓reduceIte]
      exact heA _ (by omega)
    · simp only [h, ↓reduceIte]
      exact hdA _ (by omega)
  · -- the first agent
    rcases Nat.eq_zero_or_pos u with hu | hu
    · subst hu
      simp only [lt_self_iff_false, ↓reduceIte, Nat.sub_zero, hd0]
      rw [← he0]
      exact helast
    · simp only [hu, ↓reduceIte, Nat.sub_zero]
      exact helast
  · -- the pairs
    rcases Nat.lt_or_ge (i + 1) u with h1 | h1
    · simp only [h1, (show i < u by omega), ↓reduceIte]
      have hp := hepair (u - i - 1) (by omega)
      have hl := helink (u - i - 1) (by omega)
      rw [show u - i - 1 + 1 = u - i by omega] at hp hl
      rw [show u - (i + 1) = u - i - 1 by omega, pair_comm, ← hl]
      exact hp
    · rcases Nat.lt_or_ge i u with h2 | h2
      · obtain rfl : u = i + 1 := by omega
        simp only [h2, lt_self_iff_false, ↓reduceIte, Nat.sub_self, hd0]
        have hp := hepair 0 (by omega)
        have hl := helink 0 (by omega)
        rw [he0] at hp hl
        rw [show i + 1 - i = 1 by omega, pair_comm, ← hl]
        exact hp
      · simp only [(show ¬ i < u by omega), (show ¬ i + 1 < u by omega), ↓reduceIte]
        have := hpair (i - u) (by omega)
        rw [show i - u + 1 = i + 1 - u by omega] at this
        exact this
  · -- the last agent
    simp only [(show ¬ u + t + 1 - 1 < u by omega), ↓reduceIte,
      show u + t + 1 - 1 - u = t by omega]
    exact hlast

-- The arrows from buyers persist from the iterate `k` to the iterate `k + 1`.
private theorem snd_sub (hA : N.IsChainStable A) {k : ℕ}
    (hsub : ∀ j < k, (N.iter A j).1 ⊆ (N.iter A (j + 1)).1 ∧
      ofDual (N.iter A j).2 ⊆ ofDual (N.iter A (j + 1)).2)
    (hnet : ∀ j ≤ k, network (N.iter A j) ⊆ A) :
    ofDual (N.iter A k).2 ⊆ ofDual (N.iter A (k + 1)).2 := by
  have hmono : ∀ j ≤ k, A ⊆ (N.iter A j).1 ∧ A ⊆ ofDual (N.iter A j).2 := by
    intro j hj
    induction j with
    | zero => exact ⟨subset_rfl, subset_rfl⟩
    | succ j ih =>
      obtain ⟨h1, h2⟩ := ih (by omega)
      exact ⟨h1.trans (hsub j (by omega)).1, h2.trans (hsub j (by omega)).2⟩
  intro x hx
  rw [iter_succ, mem_step_snd]
  set o := N.buyer x with ho
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [iter_zero] at hx
    rw [offersTo_iter_zero]
    have hxo : x ∈ A ∩ N.contracts o := mem_inter.2 ⟨hx, mem_contracts.2 (Or.inr rfl)⟩
    rw [union_eq_left.2 (singleton_subset_iff.2 hxo), hA.1 o]
    exact hxo
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [iter_succ, mem_step_snd] at hx
  by_contra hxc
  set O := N.offersTo (N.iter A (k' + 1)) o
  have hsub1 : N.choice o (O ∪ {x}) ⊆ O := by
    intro w hw
    rcases mem_union.1 (N.choice_subset o _ hw) with h | h
    · exact h
    · rw [mem_singleton] at h
      exact absurd (h ▸ hw) hxc
  have hS : N.choice o (O ∪ {x}) = N.choice o O := (N.choice_irc o hsub1 subset_union_left).symm
  -- The choice from the offers lies in `A`: its contracts have both arrows.
  have hSA : N.choice o O ⊆ A ∩ N.contracts o := by
    intro w hw
    have hwO : w ∈ O := N.choice_subset o O hw
    have hwc : w ∈ N.choice o (O ∪ {w}) := by
      rwa [union_eq_left.2 (singleton_subset_iff.2 hwO)]
    refine mem_inter.2 ⟨?_, N.offersTo_subset_contracts _ o hwO⟩
    rcases mem_offersTo.1 hwO with ⟨hw1, hwb⟩ | ⟨hw2, hws⟩
    · have hw2' : w ∈ ofDual (N.iter A (k' + 1 + 1)).2 := by
        rw [iter_succ, mem_step_snd, hwb]
        exact hwc
      exact mem_of_arrows hA hsub hnet le_rfl (by omega) hw1 hw2'
    · have hw1' : w ∈ (N.iter A (k' + 1 + 1)).1 := by
        rw [iter_succ, mem_step_fst, hws]
        exact hwc
      exact mem_of_arrows hA hsub hnet (by omega) le_rfl hw1' hw2
  have hAO : A ∩ N.contracts o ⊆ O := by
    intro w hw
    obtain ⟨hwA, hwo⟩ := mem_inter.1 hw
    rcases mem_contracts.1 hwo with hs | hb
    · exact mem_offersTo.2 (Or.inr ⟨(hmono _ le_rfl).2 hwA, hs⟩)
    · exact mem_offersTo.2 (Or.inl ⟨(hmono _ le_rfl).1 hwA, hb⟩)
  have hSeq : N.choice o (O ∪ {x}) = A ∩ N.contracts o := by
    rw [hS, ← N.choice_irc o hSA hAO, hA.1 o]
  -- Same-side substitutes, then cross-side complements, back to the iterate `k'`.
  set U' := (N.iter A k').1 ∩ N.buys o
  set D' := ofDual (N.iter A k').2 ∩ N.sells o
  set D := ofDual (N.iter A (k' + 1)).2 ∩ N.sells o
  set Ab := A ∩ N.buys o
  have hxB : x ∈ N.buys o := mem_buys.2 rfl
  have hAo : A ∩ N.contracts o = Ab ∪ A ∩ N.sells o := by
    rw [contracts_eq_buys_union_sells, inter_union_distrib_left]
  have hAsD : A ∩ N.sells o ⊆ D := inter_subset_inter_right (hmono _ le_rfl).2
  have hAbU' : Ab ⊆ U' := inter_subset_inter_right (hmono k' (by omega)).1
  have hD'D : D' ⊆ D := inter_subset_inter_right (hsub k' (by omega)).2
  have hsmall : N.choice o (Ab ∪ {x} ∪ D) = A ∩ N.contracts o := by
    rw [← hSeq]
    refine N.choice_irc o ?_ ?_
    · rw [hSeq, hAo]
      exact union_subset (subset_union_left.trans subset_union_left)
        (hAsD.trans subset_union_right)
    · have hO : O = (N.iter A (k' + 1)).1 ∩ N.buys o ∪ D := offersTo_eq _ _
      rw [hO]
      intro w
      simp only [mem_union, mem_singleton]
      rintro ((h | h) | h)
      · exact Or.inl (Or.inl (inter_subset_inter_right (hmono _ le_rfl).1 h))
      · exact Or.inr h
      · exact Or.inl (Or.inr h)
  have hfs1 := N.fullSubstitutability' o (Yb := Ab ∪ {x}) (Ybt := U' ∪ {x}) (Ys := D) (Yst := D)
    (union_subset_union hAbU' subset_rfl)
    (union_subset inter_subset_right (singleton_subset_iff.2 hxB)) subset_rfl inter_subset_right
  have hfs4 := N.fullSubstitutability' o (Yb := U' ∪ {x}) (Ybt := U' ∪ {x}) (Ys := D') (Yst := D)
    subset_rfl (union_subset inter_subset_right (singleton_subset_iff.2 hxB)) hD'D
    inter_subset_right
  have hmenu : N.offersTo (N.iter A k') o ∪ {x} = U' ∪ {x} ∪ D' := by
    rw [offersTo_eq]
    ext w
    simp only [mem_union, mem_singleton, U', D']
    tauto
  rw [hmenu] at hx
  have h4 := (mem_inter.1 (hfs4.2.2.2 (mem_inter.2 ⟨hx, hxB⟩))).1
  have h1 := (mem_inter.1 (hfs1.1 (mem_inter.2 ⟨mem_inter.2 ⟨h4, hxB⟩, by simp⟩))).1
  rw [hsmall, ← hSeq] at h1
  exact hxc h1

-- Ostrovsky's induction: both sets of arrows of the iterates grow by inclusion, and their networks
-- lie within `A`.
private theorem iter_spec (hA : N.IsChainStable A) (k : ℕ) :
    (∀ j < k, (N.iter A j).1 ⊆ (N.iter A (j + 1)).1 ∧
      ofDual (N.iter A j).2 ⊆ ofDual (N.iter A (j + 1)).2) ∧
    (∀ j ≤ k, network (N.iter A j) ⊆ A) := by
  induction k with
  | zero =>
    refine ⟨fun j hj ↦ absurd hj (Nat.not_lt_zero _), fun j hj ↦ ?_⟩
    obtain rfl : j = 0 := by omega
    intro x hx
    rw [iter_zero] at hx
    exact (mem_network.1 hx).1
  | succ k ih =>
    obtain ⟨hsub, hnet⟩ := ih
    have hnet1 : network (N.iter A (k + 1)) ⊆ A := fun x hx ↦
      mem_of_arrows hA hsub hnet le_rfl le_rfl (mem_network.1 hx).1 (mem_network.1 hx).2
    have hk2 : ofDual (N.iter A k).2 ⊆ ofDual (N.iter A (k + 1)).2 := snd_sub hA hsub hnet
    have hk1 : (N.iter A k).1 ⊆ (N.iter A (k + 1)).1 := by
      have := snd_sub (N := N.reverse) (isChainStable_reverse.2 hA) (reverse_sub hsub)
        (reverse_net hnet)
      rwa [reverse_iter, reverse_iter] at this
    refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · rcases Nat.lt_or_ge j k with h | h
      · exact hsub j h
      · obtain rfl : j = k := by omega
        exact ⟨hk1, hk2⟩
    · rcases Nat.lt_or_ge j (k + 1) with h | h
      · exact hnet j (by omega)
      · obtain rfl : j = k + 1 := by omega
        exact hnet1

/- Ostrovsky's Lemma 1 (second part): every chain-stable network is the network of a fixed point
of `T`. -/
theorem exists_fixed_network_eq (hA : N.IsChainStable A) : ∃ p, N.step p = p ∧ network p = A := by
  have hsubk : ∀ k, (N.iter A k).1 ⊆ (N.iter A (k + 1)).1 ∧
      ofDual (N.iter A k).2 ⊆ ofDual (N.iter A (k + 1)).2 :=
    fun k ↦ (iter_spec hA (k + 1)).1 k (Nat.lt_succ_self k)
  have hnetk : ∀ k, network (N.iter A k) ⊆ A := fun k ↦ (iter_spec hA k).2 k le_rfl
  have hA0 : ∀ k, A ⊆ network (N.iter A k) := by
    intro k
    induction k with
    | zero =>
      intro x hx
      rw [iter_zero]
      exact mem_network.2 ⟨hx, hx⟩
    | succ k ih =>
      intro x hx
      obtain ⟨h1, h2⟩ := mem_network.1 (ih hx)
      exact mem_network.2 ⟨(hsubk k).1 h1, (hsubk k).2 h2⟩
  set sz : ℕ → ℕ := fun k ↦ (N.iter A k).1.card + (ofDual (N.iter A k).2).card
  have hle : ∀ k, sz k ≤ 2 * Fintype.card X := fun k ↦ by
    have h1 := card_le_univ (N.iter A k).1
    have h2 := card_le_univ (ofDual (N.iter A k).2)
    simp only [sz]
    omega
  obtain ⟨k, hk⟩ : ∃ k, N.iter A (k + 1) = N.iter A k := by
    by_contra hne
    push Not at hne
    have hgrow : ∀ k, k ≤ sz k := by
      intro k
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have hlt : sz k < sz (k + 1) := by
          obtain ⟨h1, h2⟩ := hsubk k
          rcases eq_or_ssubset_of_subset h1 with e1 | s1
          · rcases eq_or_ssubset_of_subset h2 with e2 | s2
            · exact absurd (Prod.ext e1.symm (congrArg toDual e2).symm) (hne k)
            · have := card_lt_card s2
              simp only [sz]
              rw [e1]
              omega
          · have := card_lt_card s1
            have := card_le_card h2
            simp only [sz]
            omega
        omega
    have := hgrow (2 * Fintype.card X + 1)
    have := hle (2 * Fintype.card X + 1)
    omega
  refine ⟨N.iter A k, ?_, subset_antisymm (hnetk k) (hA0 k)⟩
  rw [← iter_succ]
  exact hk

end Converse

/-! ### Ostrovsky's Theorem 2: the extreme fixed points are side-optimal -/

section Optimality

variable {p q : Offers X}

-- A supplier of basic inputs weakly prefers the network of a lower fixed point.
private theorem weaklyPrefers_of_le_of_buys (hp : N.step p = p) (hq : N.step q = q) (hpq : p ≤ q)
    {i : I} (hi : N.buys i = ∅) :
    N.WeaklyPrefers i (network p ∩ N.contracts i) (network q ∩ N.contracts i) := by
  rw [network_inter_contracts hp, network_inter_contracts hq]
  apply weaklyPrefers_choice_of_subset
  rw [offersTo_eq, offersTo_eq, hi, inter_empty, inter_empty, empty_union, empty_union]
  exact inter_subset_inter_right hpq.2

-- A consumer of final outputs weakly prefers the network of a higher fixed point.
private theorem weaklyPrefers_of_le_of_sells (hp : N.step p = p) (hq : N.step q = q) (hpq : p ≤ q)
    {i : I} (hi : N.sells i = ∅) :
    N.WeaklyPrefers i (network q ∩ N.contracts i) (network p ∩ N.contracts i) := by
  rw [network_inter_contracts hp, network_inter_contracts hq]
  apply weaklyPrefers_choice_of_subset
  rw [offersTo_eq, offersTo_eq, hi, inter_empty, inter_empty, union_empty, union_empty]
  exact inter_subset_inter_right hpq.1

end Optimality

/-- **Chain-stable networks of an acyclic trading network.** Let $(I, X, (\succ_i)_{i \in I})$ be
an acyclic trading network with bilateral contracts and full substitutability, with choice
functions $C_i$, and let $X_i$, $X_i^b$ and $X_i^s$ be agent $i$'s contracts, buy contracts and sell
contracts. A set $A \subseteq X$ of contracts is *chain stable* if it is individually rational,
$C_i(A \cap X_i) = A \cap X_i$ for every agent $i$, and no chain blocks it: there are no $m \ge 1$
and contracts $x_1, \dots, x_m \notin A$ with $b(x_k) = s(x_{k+1})$ for $k < m$ such that every
agent $i$ chooses all of its chain contracts $C_i^{\mathrm{ch}} = \{x_1, \dots, x_m\} \cap X_i$
from them together with its contracts in $A$, $C_i^{\mathrm{ch}} \subseteq
C_i((A \cap X_i) \cup C_i^{\mathrm{ch}})$.

A *pre-network* is a pair $n = (D, U)$ of sets of contracts, those with an arrow from the seller
to the buyer and those with an arrow from the buyer to the seller, ordered by $(D, U) \le (D', U')$
when $D \subseteq D'$ and $U' \subseteq U$. The contracts on arrows pointing to agent $i$ are
$n(i) = \{x \in D : b(x) = i\} \cup \{x \in U : s(x) = i\}$. Ostrovsky's map $T$ sends $n$ to the
pre-network $(D', U')$ with $D'$ the contracts $x$ such that $x \in C_{s(x)}(n(s(x)) \cup \{x\})$
and $U'$ those such that $x \in C_{b(x)}(n(b(x)) \cup \{x\})$, and $F(D, U) = D \cap U$. Then:

1. $T$ is monotone, and its fixed points form a complete lattice: every set of fixed points has a
least fixed point above all of its elements and a greatest fixed point below all of them;
2. for every fixed point $n$ of $T$, the set $F(n)$ is chain stable;
3. every chain-stable set is $F(n)$ for some fixed point $n$ of $T$;
4. if $n_{\min}$ and $n_{\max}$ are the lowest and the highest fixed points of $T$ and $A$ is chain
stable, then every supplier of basic inputs, an agent $i$ with $X_i^b = \emptyset$, weakly
prefers $F(n_{\min}) \cap X_i$ to $A \cap X_i$ and $A \cap X_i$ to $F(n_{\max}) \cap X_i$, and
every consumer of final outputs, an agent $i$ with $X_i^s = \emptyset$, weakly prefers
$F(n_{\max}) \cap X_i$ to $A \cap X_i$ and $A \cap X_i$ to $F(n_{\min}) \cap X_i$.

Here agent $i$ weakly prefers $S$ to $S'$ when $S$ comes no later than $S'$ in its list of the
subsets of $X_i$.

Source's version: Ostrovsky's contracts also carry a serial number and a price; his chain blocks
are conditions on the first contract, the last contract and each pair of consecutive contracts of
the chain; and his Lemma 1 adds that the fixed point in 3 is unique.

Source: M. Ostrovsky, *Stability in supply chain networks*, American Economic Review 98(3) (2008),
Section I.B (chain stability, p. 903), Section II (pre-networks, the maps $T$ and $F$, Lemmas 1
and 2 and Theorem 1, pp. 905–907), Section III (Lemma 3 and Theorem 2, p. 909) and Appendix A
(the proofs of Lemmas 1–3 and Theorem 2, pp. 916–918). -/
theorem chainStable_fixedPoints (N : AcyclicTradingNetwork I X) :
    Monotone N.step ∧
    (∀ S : Set (Offers X), (∀ p ∈ S, N.step p = p) →
      (∃ q, IsLeast (upperBounds S ∩ {p | N.step p = p}) q) ∧
        ∃ q, IsGreatest (lowerBounds S ∩ {p | N.step p = p}) q) ∧
    (∀ p, N.step p = p → N.IsChainStable (network p)) ∧
    (∀ A, N.IsChainStable A → ∃ p, N.step p = p ∧ network p = A) ∧
    ∀ pmin pmax, IsLeast {p | N.step p = p} pmin → IsGreatest {p | N.step p = p} pmax →
      ∀ A, N.IsChainStable A → ∀ i,
        (N.buys i = ∅ →
          N.WeaklyPrefers i (network pmin ∩ N.contracts i) (A ∩ N.contracts i) ∧
            N.WeaklyPrefers i (A ∩ N.contracts i) (network pmax ∩ N.contracts i)) ∧
        (N.sells i = ∅ →
          N.WeaklyPrefers i (network pmax ∩ N.contracts i) (A ∩ N.contracts i) ∧
            N.WeaklyPrefers i (A ∩ N.contracts i) (network pmin ∩ N.contracts i)) := by
  refine ⟨step_mono, fun S hS ↦ ⟨?_, ?_⟩, fun p hp ↦ isChainStable_network hp,
    fun A hA ↦ exists_fixed_network_eq hA, fun pmin pmax hmin hmax A hA i ↦ ?_⟩
  · obtain ⟨q, -, hq⟩ := exists_isLeast_upperBounds (N := N) S hS
    exact ⟨q, hq⟩
  · obtain ⟨q, -, hq⟩ := exists_isGreatest_lowerBounds (N := N) S hS
    exact ⟨q, hq⟩
  · obtain ⟨p, hp, rfl⟩ := exists_fixed_network_eq hA
    have h1 : pmin ≤ p := hmin.2 hp
    have h2 : p ≤ pmax := hmax.2 hp
    exact ⟨fun hi ↦ ⟨weaklyPrefers_of_le_of_buys hmin.1 hp h1 hi,
        weaklyPrefers_of_le_of_buys hp hmax.1 h2 hi⟩,
      fun hi ↦ ⟨weaklyPrefers_of_le_of_sells hp hmax.1 h2 hi,
        weaklyPrefers_of_le_of_sells hmin.1 hp h1 hi⟩⟩

end AcyclicTradingNetwork

end MathlibExt.GameTheory.Matching.TradingNetwork
