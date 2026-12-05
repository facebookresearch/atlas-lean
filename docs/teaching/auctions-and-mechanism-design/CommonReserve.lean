/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.GameTheory.MechanismDesign.PersonalizedReserve
import MathlibExt.GameTheory.MechanismDesign.UniformTwoReserve
import MathlibExt.GameTheory.MechanismDesign.VickreyWinner
import Mathlib.Data.Fin.Tuple.Reflection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Sell at the reserve, with least-index ties

With a common nonnegative reserve, the allocation and the whole payment vector in the
price-integral calculation are the ones in the truthful, individually rational auction.
Equalities at the boundary are pointwise here, not just almost everywhere under a density.
-/

namespace AtlasTeaching.Auctions.CommonReserve

open MathlibExt.GameTheory.MechanismDesign
open SingleItemPricing

private noncomputable abbrev auction (n : ℕ) [Nonempty (Fin n)] (r : ℝ) :=
  PersonalizedReserve.lazyReserve n (fun _ ↦ r)

example {n : ℕ} [Nonempty (Fin n)] (r : ℝ) :
    (auction n r).alloc = reserveAllocation r ∧ (auction n r).pay = reservePayment r :=
  ⟨rfl, rfl⟩

example {n : ℕ} [Nonempty (Fin n)] {r : ℝ} (hr : 0 ≤ r) :
    (auction n r).IsDSIC ∧ (auction n r).IsIndividuallyRational := by
  refine ⟨PersonalizedReserve.lazyReserve_const_isDSIC hr, ?_⟩
  intro i v b hv hb
  have h := PersonalizedReserve.eagerReserve_isIndividuallyRational
    (n := n) (r := fun _ ↦ r) (fun _ ↦ hr) i v b hv hb
  simpa only [QuasilinearMechanism.utility, PersonalizedReserve.eagerReserve_const_alloc_eq_lazy hr,
    PersonalizedReserve.eagerReserve_const_pay_eq_lazy hr] using h

-- Bids are tied at 5, not merely identical in law: the first bidder wins and pays 5.
private def bids : Fin 3 → ℝ := ![5,5,2]
private lemma first : vickreyWinner bids = 0 := by
  apply (vickreyWinner_eq_iff _ _).2
  constructor
  · intro j
    fin_cases j <;> norm_num [bids]
  · intro j h
    exact False.elim (Fin.not_lt_zero j h)

private lemma second : vickreyPrice bids = 5 := by
  apply le_antisymm
  · apply (vickreyPrice_le_iff (by decide : 2 ≤ 3) bids _).2
    intro j _
    fin_cases j <;> norm_num [bids]
  · have h := (vickreyPrice_le_iff (by decide : 2 ≤ 3) bids _).1 le_rfl 1
    exact h (by rw [first]; decide)

example : reserveAllocation 3 bids = ![1,0,0] ∧ reservePayment 3 bids = ![5,0,0] ∧
    (fun i ↦ bids i * reserveAllocation 3 bids i - reservePayment 3 bids i) = ![0,0,0] := by
  have hs : 3 ≤ bids 0 := by norm_num [bids]
  refine ⟨?_, ?_, ?_⟩ <;> funext i <;>
    simp only [reserveAllocation, reservePayment, first, second, ite_eq_left hs] <;>
    fin_cases i <;> norm_num [bids, Pi.single_apply]

-- A bid of 3 reaches a reserve of 3. Winning with utility zero is not the same as no sale.
example : reserveAllocation 3 (![3,1] : Fin 2 → ℝ) 0 = 1 ∧
    reserveReceipt 3 (![3,1] : Fin 2 → ℝ) = 3 := by
  norm_num [reserveAllocation, vickreyWinner_finTwo, reserveReceipt_finTwo]

-- For one bidder, the highest rival bid is defined to be zero.
private lemma singleOut (b r : ℝ) (hr : 0 ≤ r) :
    reserveAllocation r (fun _ : Fin 1 ↦ b) 0 = (if r ≤ b then 1 else 0) ∧
    reservePayment r (fun _ : Fin 1 ↦ b) 0 = (if r ≤ b then r else 0) := by
  have hw : vickreyWinner (fun _ : Fin 1 ↦ b) = 0 := Fin.eq_zero _
  have hp : vickreyPrice (fun _ : Fin 1 ↦ b) = 0 := by simp [vickreyPrice, hw]
  by_cases hb : r ≤ b <;> simp [reserveAllocation, reservePayment, hw, hp, hr, hb]

example : reservePayment 3 (fun _ : Fin 1 ↦ (4 : ℝ)) 0 = 3 ∧
    reserveAllocation 3 (fun _ : Fin 1 ↦ (2 : ℝ)) 0 = 0 ∧
    reservePayment 0 (fun _ : Fin 1 ↦ (4 : ℝ)) 0 = 0 := by
  rw [(singleOut 4 3 (by norm_num)).2, (singleOut 2 3 (by norm_num)).1,
    (singleOut 4 0 (by norm_num)).2]
  norm_num

end AtlasTeaching.Auctions.CommonReserve
