/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.TradingNetwork.ChainStability
import Mathlib.Data.Fin.VecNotation

/-! # Tests for acyclic trading networks and chain-stable networks

`chain`: a supplier `0`, an intermediary `1` and a consumer `2`, with contracts `0 = (0 → 1)` and
`1 = (1 → 2)`. The supplier and the consumer want their contract; the intermediary wants both
contracts or neither. The full network is the network of a fixed point of `T`, so it is chain
stable, and the empty network is not: the chain `0, 1` blocks it.

`market`: suppliers `0`, `1` and consumers `2`, `3`, one contract per pair: `0 = (0 → 2)`,
`1 = (0 → 3)`, `2 = (1 → 2)`, `3 = (1 → 3)`. Each agent wants at most one contract; supplier `0`
prefers consumer `2`, supplier `1` prefers consumer `3`, consumer `2` prefers supplier `1` and
consumer `3` prefers supplier `0`. One step of `T` from the lowest pre-network reaches its lowest
fixed point, whose network `{0, 3}` the suppliers like best; one step from the highest pre-network
reaches its highest fixed point, whose network `{1, 2}` the consumers like best.
-/

namespace MathlibExtTest.GameTheory.Matching.TradingNetwork

open Finset OrderDual
open MathlibExt.GameTheory.Matching.Contracts
open MathlibExt.GameTheory.Matching.TradingNetwork
open MathlibExt.GameTheory.Matching.TradingNetwork.AcyclicTradingNetwork

/-! ### Building networks -/

-- A ranking of the agents in which every seller comes before its buyer makes the network acyclic.
theorem acyclic_of_rank {I X : Type*} (seller buyer : X → I) (r : I → ℕ)
    (h : ∀ x, r (seller x) < r (buyer x)) (i : I) :
    ¬ Relation.TransGen (fun a b ↦ ∃ x, seller x = a ∧ buyer x = b) i i := by
  have key : ∀ a b, Relation.TransGen (fun a b ↦ ∃ x, seller x = a ∧ buyer x = b) a b →
      r a < r b := by
    intro a b hab
    induction hab with
    | single h' =>
      obtain ⟨x, rfl, rfl⟩ := h'
      exact h x
    | tail _ h' ih =>
      obtain ⟨x, hx, rfl⟩ := h'
      exact ih.trans (hx ▸ h x)
  exact fun hi ↦ lt_irrefl _ (key i i hi)

-- Full substitutability, checked on the subsets of each agent's buy and sell contracts.
theorem fullSubstitutability_of_powerset {I X : Type*} [Fintype I] [Fintype X] [DecidableEq I]
    [DecidableEq X] (seller buyer : X → I) (pref : I → List (Finset X))
    (h : ∀ i, ∀ Ybt ∈ (univ.filter (fun x ↦ buyer x = i)).powerset, ∀ Yb ∈ Ybt.powerset,
      ∀ Yst ∈ (univ.filter (fun x ↦ seller x = i)).powerset, ∀ Ys ∈ Yst.powerset,
      (Market.rankedChoice (pref i) (Ybt ∪ Ys)).filter (fun x ↦ buyer x = i) ∩ Yb ⊆
          (Market.rankedChoice (pref i) (Yb ∪ Ys)).filter (fun x ↦ buyer x = i) ∧
        (Market.rankedChoice (pref i) (Yb ∪ Yst)).filter (fun x ↦ seller x = i) ∩ Ys ⊆
          (Market.rankedChoice (pref i) (Yb ∪ Ys)).filter (fun x ↦ seller x = i) ∧
        (Market.rankedChoice (pref i) (Yb ∪ Ys)).filter (fun x ↦ seller x = i) ⊆
          (Market.rankedChoice (pref i) (Ybt ∪ Ys)).filter (fun x ↦ seller x = i) ∧
        (Market.rankedChoice (pref i) (Yb ∪ Ys)).filter (fun x ↦ buyer x = i) ⊆
          (Market.rankedChoice (pref i) (Yb ∪ Yst)).filter (fun x ↦ buyer x = i)) :
    ∀ (i : I) (Yb Ybt Ys Yst : Finset X), Yb ⊆ Ybt →
      Ybt ⊆ univ.filter (fun x ↦ buyer x = i) → Ys ⊆ Yst →
      Yst ⊆ univ.filter (fun x ↦ seller x = i) →
      (Market.rankedChoice (pref i) (Ybt ∪ Ys)).filter (fun x ↦ buyer x = i) ∩ Yb ⊆
          (Market.rankedChoice (pref i) (Yb ∪ Ys)).filter (fun x ↦ buyer x = i) ∧
        (Market.rankedChoice (pref i) (Yb ∪ Yst)).filter (fun x ↦ seller x = i) ∩ Ys ⊆
          (Market.rankedChoice (pref i) (Yb ∪ Ys)).filter (fun x ↦ seller x = i) ∧
        (Market.rankedChoice (pref i) (Yb ∪ Ys)).filter (fun x ↦ seller x = i) ⊆
          (Market.rankedChoice (pref i) (Ybt ∪ Ys)).filter (fun x ↦ seller x = i) ∧
        (Market.rankedChoice (pref i) (Yb ∪ Ys)).filter (fun x ↦ buyer x = i) ⊆
          (Market.rankedChoice (pref i) (Yb ∪ Yst)).filter (fun x ↦ buyer x = i) :=
  fun i _ Ybt _ Yst h1 h2 h3 h4 ↦
    h i Ybt (mem_powerset.2 h2) _ (mem_powerset.2 h1) Yst (mem_powerset.2 h4) _ (mem_powerset.2 h3)

/-! ### A three-agent supply chain -/

def chainSeller : Fin 2 → Fin 3 := ![0, 1]

def chainBuyer : Fin 2 → Fin 3 := ![1, 2]

def chainPref : Fin 3 → List (Finset (Fin 2)) := ![[{0}, ∅], [{0, 1}, ∅, {0}, {1}], [{1}, ∅]]

def chain : AcyclicTradingNetwork (Fin 3) (Fin 2) where
  seller := chainSeller
  buyer := chainBuyer
  seller_ne_buyer := by decide
  acyclic := acyclic_of_rank chainSeller chainBuyer (fun i ↦ i.val) (by decide)
  pref := chainPref
  pref_nodup := by decide
  mem_pref := by decide
  fullSubstitutability := fullSubstitutability_of_powerset _ _ _ (by decide)

-- The intermediary chooses both contracts or neither.
example : chain.choice 1 {0, 1} = {0, 1} ∧ chain.choice 1 {0} = ∅ ∧ chain.choice 1 {1} = ∅ := by
  decide

-- All arrows form a fixed point of `T`, whose network is the full network.
theorem chain_step_top : chain.step (univ, toDual univ) = (univ, toDual univ) := by decide

example : chain.IsChainStable univ := by
  have h := isChainStable_network chain_step_top
  rwa [show network ((univ, toDual univ) : Market.Offers (Fin 2)) = univ by decide] at h

-- The chain `0, 1` blocks the empty network.
example : ¬ chain.IsChainStable ∅ := by
  rintro ⟨-, hblock⟩
  refine hblock 2 (fun k ↦ if k = 0 then 0 else 1) ⟨by decide, fun k hk ↦ ?_, fun k _ ↦ ?_, ?_⟩
  · obtain rfl : k = 0 := by omega
    decide
  · simp
  · decide

/-! ### A two-by-two market -/

def marketSeller : Fin 4 → Fin 4 := ![0, 0, 1, 1]

def marketBuyer : Fin 4 → Fin 4 := ![2, 3, 2, 3]

def marketPref : Fin 4 → List (Finset (Fin 4)) :=
  ![[{0}, {1}, ∅, {0, 1}], [{3}, {2}, ∅, {2, 3}], [{2}, {0}, ∅, {0, 2}], [{1}, {3}, ∅, {1, 3}]]

def market : AcyclicTradingNetwork (Fin 4) (Fin 4) where
  seller := marketSeller
  buyer := marketBuyer
  seller_ne_buyer := by decide
  acyclic := acyclic_of_rank marketSeller marketBuyer (fun i ↦ i.val / 2) (by decide)
  pref := marketPref
  pref_nodup := by decide
  mem_pref := by decide
  fullSubstitutability := fullSubstitutability_of_powerset _ _ _ (by decide)

-- The lowest pre-network: every arrow from a buyer and none from a seller.
def bot : Market.Offers (Fin 4) := (∅, toDual univ)

-- The highest pre-network: every arrow from a seller and none from a buyer.
def top : Market.Offers (Fin 4) := (univ, toDual ∅)

theorem market_step_step_bot : market.step (market.step bot) = market.step bot := by decide

theorem market_step_step_top : market.step (market.step top) = market.step top := by decide

-- The networks of the two fixed points are the two stable matchings.
theorem network_step_bot : network (market.step bot) = {0, 3} := by decide

theorem network_step_top : network (market.step top) = {1, 2} := by decide

theorem isLeast_step_bot : IsLeast {p | market.step p = p} (market.step bot) := by
  refine ⟨market_step_step_bot, fun q hq ↦ ?_⟩
  rw [← show market.step q = q from hq]
  exact step_mono ⟨empty_subset _, subset_univ _⟩

theorem isGreatest_step_top : IsGreatest {p | market.step p = p} (market.step top) := by
  refine ⟨market_step_step_top, fun q hq ↦ ?_⟩
  rw [← show market.step q = q from hq]
  exact step_mono ⟨subset_univ _, empty_subset _⟩

-- Supplier `0` weakly prefers its contract in the lowest fixed point's network to its contract in
-- the chain-stable network `{1, 2}`, and the two differ.
example : market.WeaklyPrefers 0 ({0, 3} ∩ market.contracts 0) ({1, 2} ∩ market.contracts 0) ∧
    {0, 3} ∩ market.contracts 0 ≠ {1, 2} ∩ market.contracts 0 := by
  have hA : market.IsChainStable {1, 2} := by
    rw [← network_step_top]
    exact isChainStable_network market_step_step_top
  have h := ((chainStable_fixedPoints market).2.2.2.2 _ _ isLeast_step_bot
    isGreatest_step_top {1, 2} hA 0).1 (by decide)
  rw [network_step_bot] at h
  exact ⟨h.1, by decide⟩

-- Consumer `2` weakly prefers its contract in the highest fixed point's network to its contract
-- in the chain-stable network `{0, 3}`.
example : market.WeaklyPrefers 2 ({1, 2} ∩ market.contracts 2) ({0, 3} ∩ market.contracts 2) := by
  have hA : market.IsChainStable {0, 3} := by
    rw [← network_step_bot]
    exact isChainStable_network market_step_step_bot
  have h := ((chainStable_fixedPoints market).2.2.2.2 _ _ isLeast_step_bot
    isGreatest_step_top {0, 3} hA 2).2 (by decide)
  rw [network_step_top] at h
  exact h.1

-- A network that is not individually rational is not chain stable: supplier `0` drops a contract.
example : ¬ market.IsChainStable {0, 1} := by
  rintro ⟨hir, -⟩
  exact absurd (hir 0) (by decide)

end MathlibExtTest.GameTheory.Matching.TradingNetwork
