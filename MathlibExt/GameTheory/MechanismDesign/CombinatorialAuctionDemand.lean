/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
public import MathlibExt.GameTheory.MechanismDesign.CombinatorialAuctionLP

/-!
# Demand at item prices and gross substitutes

Demand is a correspondence: if several bundles maximize surplus, each is a valid answer to
an item-price demand query. No computational assumption on the representation of a valuation
is needed for nonemptiness on a finite set of goods.

Source: Blumrosen and Nisan, “Combinatorial Auctions”, in *Algorithmic Game Theory* (2007),
Definitions 11.11, 11.12, 11.17 and 11.28; §§11.5.1 and 11.7.1.
-/

@[expose] public section

namespace MathlibExt.GameTheory.MechanismDesign.CombinatorialAuction

/-- **Bundle demand at item prices.** Every surplus maximizer, including the empty bundle
when optimal. The item type need not be finite, but each bundle is finite. Neither free disposal
(monotonicity) nor normalization nor nonnegative item prices are required here.
Source: Blumrosen and Nisan (2007), Definition 11.11. -/
def demand {M : Type*} (v : Finset M → ℝ) (p : M → ℝ) : Set (Finset M) :=
  {S | ∀ T, v T - ∑ j ∈ T, p j ≤ v S - ∑ j ∈ S, p j}

/-- **Nonempty demand.** A finite item-price demand query has at least one legal answer, even for no goods.
Source: Blumrosen and Nisan (2007), Definition 11.11. -/
theorem demand_nonempty {M : Type*} [Fintype M] (v : Finset M → ℝ) (p : M → ℝ) :
    (demand v p).Nonempty := by
  classical
  obtain ⟨S, _, h⟩ := Finset.exists_max_image (Finset.univ : Finset (Finset M))
    (fun T => v T - ∑ j ∈ T, p j) Finset.univ_nonempty
  exact ⟨S, fun T => h T (Finset.mem_univ T)⟩

section DemandTransformations

variable {M : Type*}

/-- Adding the same constant to every bundle value preserves the whole demand correspondence. -/
theorem demand_add_const (v : Finset M → ℝ) (c : ℝ) (p : M → ℝ) :
    demand (fun S => v S + c) p = demand v p := by
  ext S
  simp only [demand, Set.mem_ofPred_eq]
  exact forall_congr' fun T => by constructor <;> intro h <;> linarith

/-- Scaling every value and item price by the same positive factor preserves demand. -/
theorem demand_smul (v : Finset M → ℝ) (p : M → ℝ) {r : ℝ} (hr : 0 < r) :
    demand (fun S => r * v S) (fun j => r * p j) = demand v p := by
  ext S
  simp only [demand, Set.mem_ofPred_eq, ← Finset.mul_sum, ← mul_sub]
  exact forall_congr' fun T =>
    ⟨fun h => le_of_mul_le_mul_left h hr, fun h => mul_le_mul_of_nonneg_left h hr.le⟩

/-- For `0 < r`, replacing every bundle value `v S` by `r * v S + c` and every item price
`p j` by `r * p j` leaves the set of demanded bundles unchanged. -/
theorem demand_affine (v : Finset M → ℝ) (p : M → ℝ) {r : ℝ} (hr : 0 < r) (c : ℝ) :
    demand (fun S => r * v S + c) (fun j => r * p j) = demand v p := by
  rw [demand_add_const (fun S => r * v S) c, demand_smul v p hr]

end DemandTransformations

/-- **Gross substitutes on nonnegative item prices.** Every bundle demanded before a price
increase has some extension of its unchanged-price items among the new demanded bundles.
The extension may depend on the old bundle; it need not be every new demand. On valuations
without free disposal this price-restricted condition can hold even for a non-submodular
valuation: negative values on all nonempty bundles can make only the empty bundle demanded.
The submodularity implication in the auction setting assumes monotonicity.
Source: Blumrosen and Nisan (2007), Definition 11.28. -/
def IsGrossSubstitutes {M : Type*} (v : Finset M → ℝ) : Prop :=
  ∀ p q : M → ℝ, (∀ j, 0 ≤ p j) → p ≤ q → ∀ S ∈ demand v p,
    ∃ T ∈ demand v q, ∀ j ∈ S, p j = q j → j ∈ T

/-- **Equilibrium bundles are demanded.** Each assignment is a legal demand answer.
Source: Blumrosen and Nisan (2007), Definition 11.12. -/
theorem IsWalrasian.mem_demand {ι M : Type*} [Fintype ι] [Fintype M]
    {v : ι → Finset M → ℝ} {A : ι → Finset M} {p : M → ℝ}
    (h : IsWalrasian v A p) (i : ι) : A i ∈ CombinatorialAuction.demand (v i) p := h.demand i

/-- **Demand for an additive valuation.** A maximizing bundle includes every good with positive
net value and excludes every good with negative net value. Zero margins are optional.
Source: Blumrosen and Nisan (2007), Definitions 11.11 and 11.17. -/
theorem mem_demand_sum_iff {M : Type*} (w p : M → ℝ) (S : Finset M) :
    S ∈ demand (fun T => ∑ j ∈ T, w j) p ↔
      (∀ j ∈ S, p j ≤ w j) ∧ (∀ j ∉ S, w j ≤ p j) := by
  classical
  change (∀ T : Finset M, (∑ j ∈ T, w j) - (∑ j ∈ T, p j) ≤
    (∑ j ∈ S, w j) - ∑ j ∈ S, p j) ↔ _
  simp only [← Finset.sum_sub_distrib]
  constructor
  · intro h
    constructor
    · intro j hj
      have he := Finset.sum_erase_add S (fun k => w k - p k) hj
      linarith [h (S.erase j)]
    · intro j hj
      have hi := h (insert j S)
      rw [Finset.sum_insert hj] at hi
      linarith
  · rintro ⟨hin, hout⟩ T
    calc
      ∑ j ∈ T, (w j - p j) ≤ ∑ j ∈ T ∩ S, (w j - p j) := by
        apply Finset.sum_le_sum_of_subset_of_nonpos Finset.inter_subset_left
        intro j hj h
        exact sub_nonpos.mpr (hout j (fun hs => h (Finset.mem_inter.mpr ⟨hj, hs⟩)))
      _ ≤ ∑ j ∈ S, (w j - p j) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
          (fun j hj _ => sub_nonneg.mpr (hin j hj))

/-- **Additive valuations are gross substitutes.** At the new prices choose all goods with
nonnegative margin, so an unchanged-price good formerly demanded is retained, even in a tie.
Source: Blumrosen and Nisan (2007), §11.7.1, following Definition 11.28. -/
theorem isGrossSubstitutes_sum {M : Type*} [Fintype M] (w : M → ℝ) :
    IsGrossSubstitutes (fun S => ∑ j ∈ S, w j) := by
  classical
  intro p q _ _ S hS
  refine ⟨Finset.univ.filter (fun j => q j ≤ w j), (mem_demand_sum_iff ..).2 ⟨?_, ?_⟩, ?_⟩
  · intro j hj
    exact (Finset.mem_filter.mp hj).2
  · intro j hj
    exact le_of_not_ge (fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩))
  · intro j hj heq
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq ▸ ((mem_demand_sum_iff ..).1 hS).1 j hj⟩

end MathlibExt.GameTheory.MechanismDesign.CombinatorialAuction
