/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.PersonalizedReserve
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-! # Tests for personalized and anonymous reserves

Worked profiles distinguish eager filtering from lazy reserves, anonymous reserves from anonymous
pricing, and check ties, empty sales, one bidder, acceptance at equality, a winner whose only
rival is discarded, and the posted-price comparison at a negative common price.
-/

open MathlibExt.GameTheory.MechanismDesign MathlibExt.GameTheory.MechanismDesign.PersonalizedReserve
open Set

/-! ### Anonymous reserve versus anonymous price: values `(5, 4)`, price or reserve `2` -/

private lemma filtered_54 : filteredBid (fun _ : Fin 2 => (2 : ℝ)) ![5, 4] = ![5, 4] := by
  funext j; fin_cases j <;> norm_num [filteredBid]

private lemma winner_54 : eagerWinner (fun _ : Fin 2 => (2 : ℝ)) ![5, 4] = 0 := by
  rw [eagerWinner, filtered_54]
  apply vickreyWinner_eq_of_forall_lt
  intro j hj; fin_cases j
  · exact absurd rfl hj
  · norm_num

private lemma vprice_54 : vickreyPrice (![5, 4] : Fin 2 → ℝ) = 4 := by
  have hw : vickreyWinner (![5, 4] : Fin 2 → ℝ) = 0 := by
    apply vickreyWinner_eq_of_forall_lt
    intro j hj; fin_cases j
    · exact absurd rfl hj
    · norm_num
  apply le_antisymm
  · apply vickreyPrice_le_of_forall (by norm_num)
    intro j hj; rw [hw] at hj; fin_cases j
    · exact absurd rfl hj
    · norm_num
  · have := le_vickreyPrice (![5, 4] : Fin 2 → ℝ) (j := 1) (by rw [hw]; decide)
    simpa using this

/-- The anonymous-reserve auction sells to bidder `0` at the second value `4`. -/
example : ∑ i, (anonymousReserve 2 2).pay ![5, 4] i = 4 := by
  rw [revenue_eq, ite_eq_left ⟨0, by norm_num⟩, eagerPrice, filtered_54, vprice_54]
  norm_num

/-- Posting the anonymous price `2` collects `2` on the same profile: the reserve auction
collects strictly more, so the two rules have different payments. -/
example : (if ∃ i, (2 : ℝ) ≤ (![5, 4] : Fin 2 → ℝ) i then (2 : ℝ) else 0) = 2 ∧
    (2 : ℝ) < ∑ i, (anonymousReserve 2 2).pay ![5, 4] i := by
  refine ⟨ite_eq_left ⟨0, by norm_num⟩, ?_⟩
  rw [revenue_eq, ite_eq_left ⟨0, by norm_num⟩, eagerPrice, filtered_54, vprice_54]
  norm_num

/-! ### Eager versus lazy: bids `(5, 8)`, reserves `(2, 10)` -/

private lemma filtered_58 : filteredBid (![2, 10] : Fin 2 → ℝ) ![5, 8] = ![5, -1] := by
  funext j; fin_cases j <;> norm_num [filteredBid]

private lemma winner_58 : eagerWinner (![2, 10] : Fin 2 → ℝ) ![5, 8] = 0 := by
  rw [eagerWinner, filtered_58]
  apply vickreyWinner_eq_of_forall_lt
  intro j hj; fin_cases j
  · exact absurd rfl hj
  · norm_num

private lemma vwinner_58 : vickreyWinner (![5, 8] : Fin 2 → ℝ) = 1 := by
  apply vickreyWinner_eq_of_forall_lt
  intro j hj; fin_cases j
  · norm_num
  · exact absurd rfl hj

/-- Eager filtering discards bidder `1` (below its reserve `10`) and sells to bidder `0`. -/
example : (eagerReserve 2 ![2, 10]).alloc ![5, 8] 0 = 1 := by
  rw [eagerReserve_alloc, ite_eq_left ⟨⟨0, by norm_num⟩, winner_58⟩]

/-- Eager revenue is bidder `0`'s reserve `2`: the discarded bid `8` sets no price. -/
example : ∑ i, (eagerReserve 2 ![2, 10]).pay ![5, 8] i = 2 := by
  have hw : vickreyWinner (![5, -1] : Fin 2 → ℝ) = 0 := by
    rw [← filtered_58]; exact winner_58
  have hp : vickreyPrice (![5, -1] : Fin 2 → ℝ) ≤ 2 := by
    apply vickreyPrice_le_of_forall (by norm_num)
    intro j hj; rw [hw] at hj; fin_cases j
    · exact absurd rfl hj
    · norm_num
  rw [revenue_eq, ite_eq_left ⟨0, by norm_num⟩, eagerPrice, winner_58, filtered_58]
  simp only [Matrix.cons_val_zero]
  exact max_eq_left hp

/-- The lazy rule offers the item only to the highest bidder `1`, who is below its reserve, so
nothing is sold: eager and lazy reserves are different mechanisms. -/
example : (lazyReserve 2 ![2, 10]).alloc ![5, 8] = 0 ∧
    (eagerReserve 2 ![2, 10]).alloc ![5, 8] ≠ (lazyReserve 2 ![2, 10]).alloc ![5, 8] := by
  have hl : (lazyReserve 2 ![2, 10]).alloc ![5, 8] = 0 := by
    change (if (![2, 10] : Fin 2 → ℝ) (vickreyWinner ![5, 8]) ≤
        (![5, 8] : Fin 2 → ℝ) (vickreyWinner ![5, 8]) then
      (Pi.single (vickreyWinner ![5, 8]) (1 : ℝ) : Fin 2 → ℝ) else 0) = 0
    rw [vwinner_58]
    norm_num
  refine ⟨hl, fun h => ?_⟩
  have h0 := congrFun h 0
  rw [hl, eagerReserve_alloc, ite_eq_left ⟨⟨0, by norm_num⟩, winner_58⟩] at h0
  norm_num at h0

/-! ### Ties, empty sales, one bidder -/

/-- Equal bids `(3, 3)` with common reserve `1`: the least index wins and pays `3`. -/
example : Wins (fun _ : Fin 2 => (1 : ℝ)) ![3, 3] 0 ∧
    ∑ i, (anonymousReserve 2 1).pay ![3, 3] i = 3 := by
  have hf : filteredBid (fun _ : Fin 2 => (1 : ℝ)) ![3, 3] = ![3, 3] := by
    funext j; fin_cases j <;> norm_num [filteredBid]
  have hw : eagerWinner (fun _ : Fin 2 => (1 : ℝ)) ![3, 3] = 0 := by
    rw [eagerWinner, hf, vickreyWinner_eq_iff]
    refine ⟨fun j => by fin_cases j <;> norm_num, fun j hj => ?_⟩
    exact absurd hj (Fin.not_lt_zero j)
  have hp : vickreyPrice (![3, 3] : Fin 2 → ℝ) = 3 := by
    have hw' : vickreyWinner (![3, 3] : Fin 2 → ℝ) = 0 := by
      have := hw; rwa [eagerWinner, hf] at this
    apply le_antisymm
    · apply vickreyPrice_le_of_forall (by norm_num)
      intro j _; fin_cases j <;> norm_num
    · have := le_vickreyPrice (![3, 3] : Fin 2 → ℝ) (j := 1) (by rw [hw']; decide)
      simpa using this
  refine ⟨⟨⟨0, by norm_num⟩, hw⟩, ?_⟩
  rw [revenue_eq, ite_eq_left ⟨0, by norm_num⟩, eagerPrice, hf, hp]
  norm_num

/-- If every bid is below its reserve, nothing is sold. -/
example : ∑ i, (eagerReserve 2 ![1, 1]).pay ![0, 0] i = 0 := by
  rw [revenue_eq, ite_eq_right]
  rintro ⟨j, hj⟩
  fin_cases j <;> norm_num at hj

/-- One bidder with value `7` and reserve `4` pays the reserve. -/
example : ∑ i, (eagerReserve 1 ![4]).pay ![7] i = 4 := by
  have hp : vickreyPrice (filteredBid (![4] : Fin 1 → ℝ) ![7]) = 0 :=
    vickreyPrice_eq_zero_of_forall_eq_zero' _
  rw [revenue_eq, ite_eq_left ⟨0, by norm_num⟩, eagerPrice, hp]
  have : eagerWinner (![4] : Fin 1 → ℝ) ![7] = 0 := Subsingleton.elim _ _
  rw [this]
  norm_num
where
  vickreyPrice_eq_zero_of_forall_eq_zero' (c : Fin 1 → ℝ) : vickreyPrice c = 0 :=
    QuasilinearMechanism.vickreyPrice_eq_zero_of_forall_eq_zero c
      (fun j hj => absurd (Subsingleton.elim j _) hj)

/-- Acceptance at equality: a bid equal to the reserve wins and pays exactly the reserve. -/
example : Wins (![4] : Fin 1 → ℝ) ![4] 0 ∧ eagerPrice (![4] : Fin 1 → ℝ) ![4] = 4 := by
  have hw : Wins (![4] : Fin 1 → ℝ) ![4] 0 := ⟨⟨0, le_rfl⟩, Subsingleton.elim _ _⟩
  exact ⟨hw, le_antisymm (by simpa using price_le_bid (fun _ => by norm_num) hw)
    (by simpa using reserve_le_price hw)⟩

/-- The eager auction is DSIC and individually rational for any nonnegative reserves. -/
example : (eagerReserve 3 ![0, 1, 7]).IsDSIC ∧ (eagerReserve 3 ![0, 1, 7]).IsIndividuallyRational :=
  have hr : (0 : Fin 3 → ℝ) ≤ ![0, 1, 7] := fun j => by fin_cases j <;> norm_num
  ⟨eagerReserve_isDSIC hr, eagerReserve_isIndividuallyRational hr⟩

/-! ### A discarded rival, and a negative common price -/

/-- Bids `(5, 1)`, reserves `(2, 3)`: the only rival is discarded, so bidder `0` wins and pays its
reserve `2` (neither the discarded bid `1` nor the placeholder `-1`). -/
example : Wins (![2, 3] : Fin 2 → ℝ) ![5, 1] 0 ∧ eagerPrice (![2, 3] : Fin 2 → ℝ) ![5, 1] = 2 := by
  have hf : filteredBid (![2, 3] : Fin 2 → ℝ) ![5, 1] = ![5, -1] := by
    funext j; fin_cases j <;> norm_num [filteredBid]
  have hw : eagerWinner (![2, 3] : Fin 2 → ℝ) ![5, 1] = 0 := by
    rw [eagerWinner, hf]
    apply vickreyWinner_eq_of_forall_lt
    intro j hj; fin_cases j
    · exact absurd rfl hj
    · norm_num
  have hp : vickreyPrice (![5, -1] : Fin 2 → ℝ) ≤ 2 := by
    have hw' : vickreyWinner (![5, -1] : Fin 2 → ℝ) = 0 := by rw [← hf]; exact hw
    apply vickreyPrice_le_of_forall (by norm_num)
    intro j hj; rw [hw'] at hj; fin_cases j
    · exact absurd rfl hj
    · norm_num
  refine ⟨⟨⟨0, by norm_num⟩, hw⟩, ?_⟩
  rw [eagerPrice, hw, hf]
  exact max_eq_left hp

/-- The anonymous-reserve comparison needs no sign on the common price: at `ρ = -1` and bids
`(0, 0)` the reserve auction collects at least the posted-price receipt `-1`. -/
example : (if ∃ i, (-1 : ℝ) ≤ (![0, 0] : Fin 2 → ℝ) i then (-1 : ℝ) else 0) ≤
    ∑ i, (anonymousReserve 2 (-1)).pay ![0, 0] i :=
  anonymousReserve_revenue_ge _

/-- Eager revenue is nonnegative for nonnegative reserves. -/
example : 0 ≤ ∑ i, (eagerReserve 3 ![0, 1, 7]).pay ![2, 0, 9] i :=
  revenue_nonneg (fun j => by fin_cases j <;> norm_num) _
