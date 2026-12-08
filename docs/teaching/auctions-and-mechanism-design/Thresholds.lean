/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.GameTheory.MechanismDesign.VirtualValuation
import MathlibExt.GameTheory.MechanismDesign.CriticalBid
import MathlibExt.GameTheory.MechanismDesign.UniformTwoOptimalRevenue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A single-bidder reserve and the critical payment at a threshold

An allocation that sells at equality and one that withholds there have different realized
allocations and payments. At the threshold both induce the same truthful utility. On a
continuous uniform prior the boundary has zero mass, so it does not change expected receipts.
-/

namespace AtlasTeaching.Auctions.Thresholds

open Set MeasureTheory
open MathlibExt.GameTheory.MechanismDesign.SingleParameter
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

private noncomputable def alloc (c t : ℝ) : ℝ := if c ≤ t then 1 else 0
private noncomputable def pay (c t : ℝ) : ℝ := c * alloc c t

private theorem ic (a b c : ℝ) : IsIncentiveCompatibleOn (alloc c) (pay c) a b := by
  intro s _ t _
  unfold truthfulUtility pay alloc
  split_ifs <;> simp_all
  linarith

private theorem base (a c : ℝ) : truthfulUtility (alloc c) (pay c) a =
    (if c ≤ a then a - c else 0) := by
  by_cases h : c ≤ a <;> simp [truthfulUtility, pay, alloc, h]

-- For any admissible payment, its threshold charge is fixed up to the lowest type's utility.
example {a b c t : ℝ} {P : ℝ → ℝ} (hac : a ≤ c) (ht : t ∈ Icc a b)
    (h : IsIncentiveCompatibleOn (alloc c) P a b) :
    P t = (if c ≤ t then c else 0) - truthfulUtility (alloc c) P a := by
  have h₀ := (ic a b c).payment_formula ht
  have hbase : truthfulUtility (alloc c) (pay c) a = 0 := by
    rw [base]; split <;> linarith
  have hpay : pay c t = if c ≤ t then c else 0 := by
    by_cases hct : c ≤ t <;> simp [pay, alloc, hct]
  rw [hbase, sub_zero] at h₀
  rw [h.payment_formula ht, ← hpay, h₀]

-- For a positive uniform density, a price r in [0,1] earns r(1−r). This theorem is about
-- the integral of actual payments, not a formula introduced as their definition.
private lemma uniform_posted {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    (∫ t in (0 : ℝ)..1, postedPricePayment r t) = r * (1 - r) := by
  simpa using integral_postedPricePayment_mul_density (f := fun _ ↦ (1 : ℝ)) hr
    continuousOn_const (by simp)

example {Q P : ℝ → ℝ} (hi : IsIncentiveCompatibleOn Q P 0 1)
    (hQ : ∀ t ∈ Icc (0 : ℝ) 1, Q t ∈ Icc (0 : ℝ) 1) (hIR : 0 ≤ truthfulUtility Q P 0) :
    (∫ t in (0 : ℝ)..1, P t) ≤ 1 / 4 := by
  have hn : ∫ t in (0 : ℝ)..1, (fun _ : ℝ ↦ (1 : ℝ)) t = 1 := by simp
  have bound := integral_payment_mul_density_le_postedPrice (f := fun _ ↦ (1 : ℝ))
    (r := 1 / 2) zero_lt_one continuousOn_const (fun _ _ ↦ zero_lt_one) hn
    (by constructor <;> norm_num) (fun t _ ht ↦ by rw [virtualValue_unitUniform]; linarith)
    (fun t _ ht ↦ by rw [virtualValue_unitUniform]; linarith) hi hQ hIR
  rw [show (∫ t in (0 : ℝ)..1, postedPricePayment (1 / 2) t * 1) = 1 / 4 by
    simp only [mul_one]; rw [uniform_posted (by constructor <;> norm_num)]; norm_num] at bound
  simpa only [mul_one] using bound

example : (∫ t in (0 : ℝ)..1, postedPricePayment (1 / 2) t) = 1 / 4 ∧
    (∫ t in (1 / 2 : ℝ)..1, t) = 3 / 8 ∧
    (∫ t in (0 : ℝ)..1, t) - (∫ t in (1 / 2 : ℝ)..1, t) = 1 / 8 := by
  rw [uniform_posted (by constructor <;> norm_num), integral_id, integral_id]
  norm_num

example (c k : ℝ) : truthfulUtility (alloc c) (fun t ↦ pay c t + k) c = -k ∧
    truthfulUtility (postedPriceAlloc c) (fun t ↦ postedPricePayment c t + k) c = -k := by
  simp [alloc, pay, postedPriceAlloc, postedPricePayment, truthfulUtility]

-- For the same positive cutoff, crossing it wins in both conventions, whereas the bid
-- exactly at the cutoff pays the cutoff only when the endpoint is included. No finite
-- winning bid exists in the third case; its payment does not use an infimum as a price.
section CriticalBids

open MathlibExt.GameTheory.MechanismDesign.CriticalBid

example {c b : ℝ} (hc : 0 ≤ c) (hb : c < b) :
    myersonPayment (allocation (Ioi c)) b = c ∧
    myersonPayment (allocation (Ioi c)) c = 0 ∧
    myersonPayment (allocation (Ici c)) c = c ∧
    myersonPayment (allocation ∅) b = 0 := by
  have ho : Ioi c ⊆ Ici (0 : ℝ) := fun _ hx ↦ hc.trans hx.le
  have hcl : Ici c ⊆ Ici (0 : ℝ) := fun _ hx ↦ hc.trans hx
  have he : IsUpperSet (∅ : Set ℝ) := fun _ _ _ h ↦ h.elim
  rw [myersonPayment_eq (IsUpperSet.Ioi c) ho (hc.trans hb.le),
    myersonPayment_eq (IsUpperSet.Ioi c) ho hc, myersonPayment_eq (IsUpperSet.Ici c) hcl hc,
    myersonPayment_eq he (empty_subset _) (hc.trans hb.le)]
  simp [payment, cutoff, hb, csInf_Ioi, csInf_Ici]

end CriticalBids

end AtlasTeaching.Auctions.Thresholds
