/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.TradingNetwork.Basic
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.FixedPoints

/-!
# Chain-stable networks of acyclic trading networks

WORK IN PROGRESS
-/

@[expose] public section

namespace MathlibExt.GameTheory.Matching.TradingNetwork

open Finset OrderDual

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

/- A pre-network `(D, U)`: `D` holds the contracts whose arrow from the seller to the buyer is
present and `U` those whose arrow from the buyer to the seller is present. Pre-networks are
ordered by `D` increasing and `U` decreasing. -/
abbrev PreNetwork (X : Type*) := Finset X × (Finset X)ᵒᵈ

/- The contracts attached to the arrows of `p` pointing to agent `i`: the arrows from sellers to
`i` as a buyer and the arrows from buyers to `i` as a seller. -/
def offersTo (p : PreNetwork X) (i : I) : Finset X :=
  p.1.filter (fun x ↦ N.buyer x = i) ∪ (ofDual p.2).filter (fun x ↦ N.seller x = i)

/- Ostrovsky's map `T`: an arrow is kept when its origin chooses its contract from the contracts
of the arrows pointing to the origin together with that contract. -/
def step (p : PreNetwork X) : PreNetwork X :=
  (univ.filter (fun x ↦ x ∈ N.choice (N.seller x) (N.offersTo p (N.seller x) ∪ {x})),
    toDual (univ.filter (fun x ↦ x ∈ N.choice (N.buyer x) (N.offersTo p (N.buyer x) ∪ {x}))))

/- Ostrovsky's map `F`: the contracts with both arrows. -/
def network (p : PreNetwork X) : Finset X := p.1 ∩ ofDual p.2

variable {N}

theorem mem_offersTo {p : PreNetwork X} {i : I} {x : X} :
    x ∈ N.offersTo p i ↔ (x ∈ p.1 ∧ N.buyer x = i) ∨ (x ∈ ofDual p.2 ∧ N.seller x = i) := by
  simp [offersTo]

theorem offersTo_subset_contracts (p : PreNetwork X) (i : I) : N.offersTo p i ⊆ N.contracts i := by
  intro x hx
  rw [mem_offersTo] at hx
  rw [mem_contracts]
  rcases hx with h | h
  · exact Or.inr h.2
  · exact Or.inl h.2

theorem mem_step_fst {p : PreNetwork X} {x : X} :
    x ∈ (N.step p).1 ↔ x ∈ N.choice (N.seller x) (N.offersTo p (N.seller x) ∪ {x}) := by
  simp [step]

theorem mem_step_snd {p : PreNetwork X} {x : X} :
    x ∈ ofDual (N.step p).2 ↔ x ∈ N.choice (N.buyer x) (N.offersTo p (N.buyer x) ∪ {x}) := by
  simp [step]

omit [Fintype X] in
theorem mem_network {p : PreNetwork X} {x : X} :
    x ∈ network p ↔ x ∈ p.1 ∧ x ∈ ofDual p.2 := by
  simp [network]

/- The offers to `i` split into its buy contracts with an arrow from the seller and its sell
contracts with an arrow from the buyer. -/
theorem offersTo_eq (p : PreNetwork X) (i : I) :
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

variable {p : PreNetwork X}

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
def stepHom : PreNetwork X →o PreNetwork X := ⟨N.step, step_mono⟩

-- Every set of fixed points has a least fixed upper bound.
private theorem exists_isLeast_upperBounds (S : Set (PreNetwork X))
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
private theorem exists_isGreatest_lowerBounds (S : Set (PreNetwork X))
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
def reverse : AcyclicTradingNetwork I X where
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

@[simp] theorem reverse_seller : N.reverse.seller = N.buyer := rfl

@[simp] theorem reverse_buyer : N.reverse.buyer = N.seller := rfl

@[simp] theorem reverse_choice : N.reverse.choice = N.choice := rfl

theorem reverse_reverse : N.reverse.reverse = N := rfl

@[simp] theorem reverse_contracts (i : I) : N.reverse.contracts i = N.contracts i := by
  ext x
  simp only [mem_contracts, reverse_seller, reverse_buyer, or_comm]

/- Exchanging the two kinds of arrows of a pre-network. -/
def swap (p : PreNetwork X) : PreNetwork X := (ofDual p.2, toDual p.1)

theorem reverse_offersTo (p : PreNetwork X) (i : I) :
    N.reverse.offersTo (swap p) i = N.offersTo p i := by
  ext x
  simp only [mem_offersTo, swap, reverse_seller, reverse_buyer, ofDual_toDual]
  tauto

theorem reverse_step (p : PreNetwork X) : N.reverse.step (swap p) = swap (N.step p) := by
  refine Prod.ext ?_ ?_
  · ext x
    change x ∈ (N.reverse.step (swap p)).1 ↔ x ∈ ofDual (N.step p).2
    rw [mem_step_fst, mem_step_snd, reverse_offersTo, reverse_seller, reverse_choice]
  · ext x
    change x ∈ ofDual (N.reverse.step (swap p)).2 ↔ x ∈ (N.step p).1
    rw [mem_step_snd, mem_step_fst, reverse_offersTo, reverse_buyer, reverse_choice]

omit [Fintype X] in
theorem network_swap (p : PreNetwork X) : network (swap p) = network p := by
  simp [network, swap, inter_comm]

theorem isChainStable_reverse_of {A : Finset X} (hA : N.IsChainStable A) :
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

theorem isChainStable_reverse {A : Finset X} : N.reverse.IsChainStable A ↔ N.IsChainStable A :=
  ⟨fun h ↦ by simpa only [reverse_reverse] using isChainStable_reverse_of h,
    isChainStable_reverse_of⟩

end Reverse

/-! ### Ostrovsky's Lemma 1: every chain-stable network comes from a fixed point -/

section Converse

variable {A : Finset X}

variable (N) in
/- Ostrovsky's iterates `T^k (G(A))`, starting from both arrows of every contract in `A`. -/
def iter (A : Finset X) (k : ℕ) : PreNetwork X := N.step^[k] (A, toDual A)

theorem iter_zero : N.iter A 0 = (A, toDual A) := rfl

theorem iter_succ (k : ℕ) : N.iter A (k + 1) = N.step (N.iter A k) :=
  Function.iterate_succ_apply' _ _ _

theorem reverse_iter (k : ℕ) : N.reverse.iter A k = swap (N.iter A k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iter_succ, iter_succ, ih, reverse_step]

theorem offersTo_iter_zero (o : I) : N.offersTo (N.iter A 0) o = A ∩ N.contracts o := by
  rw [iter_zero, offersTo_eq, contracts_eq_buys_union_sells, inter_union_distrib_left]
  rfl

-- One step of growing a blocking chain downstream (Ostrovsky's proof of Lemma 1): an agent `o`
-- that buys `y` and keeps the arrow from itself, but does not choose `y` from its contracts in
-- `A` together with `y`, sells a contract `z ∉ A` with an arrow to `o`, and chooses both.
private theorem grow_step {q : PreNetwork X} {o : I} {y : X}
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

end Converse

end AcyclicTradingNetwork

end MathlibExt.GameTheory.Matching.TradingNetwork
