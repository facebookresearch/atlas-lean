/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.CombinatorialAuctionLP
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Walrasian item prices with indivisible goods

With one item valued at `2` by bidder 0 and `1/2` by bidder 1, price `1` supports the
allocation to the higher-valuing bidder. With two items, the pair-only and unit-demand bidders in
Blumrosen and Nisan's Example 11.14 admit no Walrasian allocation at any item prices.

Source: L. Blumrosen and N. Nisan, “Combinatorial Auctions,” Chapter 11 of *Algorithmic Game
Theory*, N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), Cambridge University
Press, 2007, §11.3.2, Definitions 11.11–11.12 (p. 277) and Example 11.14 (p. 278).
-/

@[expose] public section

open MathlibExt.GameTheory.MechanismDesign.CombinatorialAuction

namespace MathlibExtTest.GameTheory.MechanismDesign.WalrasianItemPrices

private theorem one_item (s : Finset (Fin 1)) : s = ∅ ∨ s = Finset.univ := by decide +revert

/-- At price one the high-valuing bidder takes the item, while the other strictly prefers
not buying to paying for an item worth only one half. -/
theorem one_item_equilibrium :
    IsWalrasian (fun (i : Fin 2) (s : Finset (Fin 1)) =>
      if s.Nonempty then (if i = 0 then (2 : ℝ) else 1 / 2) else 0)
      (fun i : Fin 2 => if i = 0 then (Finset.univ : Finset (Fin 1)) else ∅) (fun _ => 1) := by
  constructor
  · intro i _ j _ hij
    fin_cases i <;> fin_cases j <;> simp_all [Function.onFun]
  · intro _; norm_num
  · intro i s
    rcases one_item s with rfl | rfl <;> fin_cases i <;> norm_num
  · intro j hj
    exact False.elim (hj 0 (Finset.mem_univ _))

/-- In Blumrosen and Nisan's Example 11.14, bidder 0 (Bob) values only the pair, at three;
bidder 1 (Alice) values each nonempty bundle at two. Both value the empty bundle at zero. -/
def values (i : Fin 2) (s : Finset (Fin 2)) : ℝ :=
  if i = 0 then (if s = Finset.univ then 3 else 0) else (if s.Nonempty then 2 else 0)

private theorem two_items : ∀ s : Finset (Fin 2),
    s = ∅ ∨ s = {0} ∨ s = {1} ∨ s = Finset.univ := by decide +kernel

/-- The two-item complement/unit-demand profile has no supporting anonymous item prices. -/
theorem no_item_equilibrium : ¬ ∃ A p, IsWalrasian values A p := by
  rintro ⟨A, p, h⟩
  have hp₀ := h.price_nonneg 0
  have hp₁ := h.price_nonneg 1
  have hd := h.disjoint (Set.mem_univ 0) (Set.mem_univ 1) (by decide : (0 : Fin 2) ≠ 1)
  have h₀ := h.demand 0 ∅
  have h₃ := h.demand 0 Finset.univ
  have h₂₀ := h.demand 1 {0}
  have h₂₁ := h.demand 1 {1}
  have h₂ := h.demand 1 ∅
  have free (j : Fin 2) : j ∉ A 0 → j ∉ A 1 → p j = 0 := by
    intro h0 h1
    apply h.unallocated_price_eq_zero j
    intro i; fin_cases i <;> assumption
  have f₀ := free 0
  have f₁ := free 1
  have U : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rcases two_items (A 0) with e | e | e | e <;>
    rcases two_items (A 1) with f | f | f | f <;>
    (norm_num [e, f, values, U, Finset.sum_pair, Finset.disjoint_left, Fin.forall_fin_two,
      Finset.ext_iff] at hd) <;>
    norm_num [e, f, values, U, Finset.sum_pair, Finset.ext_iff, Fin.forall_fin_two]
      at h₀ h₃ h₂₀ h₂₁ h₂ f₀ f₁ <;> linarith

end MathlibExtTest.GameTheory.MechanismDesign.WalrasianItemPrices
