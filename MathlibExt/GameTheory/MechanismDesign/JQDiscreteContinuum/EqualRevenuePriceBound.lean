/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.PriceBound
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-! # P1 under the normalized equal-revenue price constraints

At each price `p > 1`, `p/(p+1)` is the failure probability of the additional
normalized equal-revenue buyer. The other factors are the failure probabilities
of the finite family of revenue curves at the same price. We derive both curve
constraints of P1 from that price inequality, without a mechanism-level claim.
-/

open MeasureTheory Set

namespace MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum

open AnonymousPricingConstant RevenueCurveLaw

private theorem buyerPot_le_neg_mul_log_failure {r : ℝ → ℝ} {p : ℝ} (hp : 1 < p)
    (hq0 : 0 ≤ sellQuantile r p) (hq1 : sellQuantile r p < 1) :
    buyerPot r p ≤ -(p * Real.log (1 - sellQuantile r p)) := by
  let q := sellQuantile r p
  have hf : 0 < 1 - q := sub_pos.mpr hq1
  have hg : 0 < 1 + (p - 1) * q :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sub_nonneg.mpr hp.le) hq0)
  have he : 1 + p * (q / (1 - q)) = (1 + (p - 1) * q) / (1 - q) := by
    field_simp [hf.ne']
    ring
  have hlog : Real.log (1 - q) ≤ -q := by
    linarith only [Real.log_le_sub_one_of_pos hf]
  have hm := mul_le_mul_of_nonneg_left hlog (sub_nonneg.mpr hp.le)
  unfold buyerPot
  simp only [pricingPotential, sub_sub_cancel]
  change Real.log (1 + p * (q / (1 - q))) ≤ -(p * Real.log (1 - q))
  rw [he, Real.log_div hg.ne' hf.ne']
  nlinarith only [Real.log_le_sub_one_of_pos hg, hm]

/-- For a finite buyer set `t`, curves `r i` continuous on `[0, 1]` with `r i 0 ≥ 0`, and a
price `p > 1`, if the normalized anonymous-price receipt including an equal-revenue buyer
satisfies `p * (1 - (p / (p + 1)) * ∏ i ∈ t, (1 - sellQuantile (r i) p)) ≤ 1`, then
`sellQuantile (r i) p < 1` for every `i ∈ t` and `∑ i ∈ t, buyerPot (r i) p ≤ R p`. -/
theorem price_constraints_of_equalRevenue_price {ι : Type*} (t : Finset ι)
    (r : ι → ℝ → ℝ) (hc : ∀ i ∈ t, ContinuousOn (r i) (Icc 0 1))
    (h0 : ∀ i ∈ t, 0 ≤ r i 0) {p : ℝ} (hp : 1 < p)
    (hprice : p * (1 - (p / (p + 1)) * ∏ i ∈ t, (1 - sellQuantile (r i) p)) ≤ 1) :
    (∀ i ∈ t, sellQuantile (r i) p < 1) ∧ ∑ i ∈ t, buyerPot (r i) p ≤ R p := by
  let q i := sellQuantile (r i) p
  let F := ∏ i ∈ t, (1 - q i)
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p + 1 := add_pos hp0 one_pos
  have hp2 : 0 < p ^ 2 := sq_pos_of_pos hp0
  have he : 1 - (p ^ 2)⁻¹ = (p - 1) * (p + 1) / p ^ 2 := by
    field_simp [hp2.ne']
    ring
  have hbase : 0 < 1 - (p ^ 2)⁻¹ := by
    rw [he]
    exact div_pos (mul_pos (sub_pos.mpr hp) hp1) hp2
  have hF : 1 - (p ^ 2)⁻¹ ≤ F := by
    change p * (1 - p / (p + 1) * F) ≤ 1 at hprice
    have h : p - 1 ≤ p * (p / (p + 1) * F) := by linarith only [hprice]
    have hrewrite : p * (p / (p + 1) * F) = p ^ 2 * F / (p + 1) := by ring
    rw [hrewrite] at h
    have hm := (le_div_iff₀ hp1).mp h
    rw [he, div_le_iff₀ hp2]
    simpa only [mul_comm F (p ^ 2)] using hm
  have hq (i : ι) (hi : i ∈ t) : q i ∈ Icc (0 : ℝ) 1 :=
    (sellQuantile_mem (hc i hi) (h0 i hi) p).1
  have hs (i : ι) (hi : i ∈ t) : q i < 1 := by
    by_contra! h
    have hzero : 1 - q i = 0 := sub_eq_zero.mpr (le_antisymm h (hq i hi).2)
    have hprod : F = 0 := Finset.prod_eq_zero hi hzero
    have hpos := hbase.trans_le hF
    rw [hprod] at hpos
    exact (lt_irrefl 0) hpos
  refine ⟨hs, ?_⟩
  calc
    (∑ i ∈ t, buyerPot (r i) p) ≤ ∑ i ∈ t, -(p * Real.log (1 - q i)) :=
      Finset.sum_le_sum fun i hi => buyerPot_le_neg_mul_log_failure hp (hq i hi).1 (hs i hi)
    _ = -(p * Real.log F) := by
      rw [Finset.sum_neg_distrib, ← Finset.mul_sum,
        ← Real.log_prod (fun i hi => (sub_pos.mpr (hs i hi)).ne')]
    _ ≤ R p := by
      rw [R_eq hp]
      exact neg_le_neg (mul_le_mul_of_nonneg_left (Real.log_le_log hbase hF) hp0.le)

private def onNat {n : ℕ} (r : Fin n → ℝ → ℝ) (i : ℕ) : ℝ → ℝ :=
  if hi : i < n then r ⟨i, hi⟩ else fun _ => 0

private theorem onNat_coe {n : ℕ} (r : Fin n → ℝ → ℝ) (i : Fin n) : onNat r i = r i := by
  unfold onNat
  rw [dite_eq_left i.isLt]

/-- **Program (P1) bound from normalized equal-revenue price feasibility.** For `n` buyers with
concave continuous curves `r i` on `[0, 1]` satisfying `r i 0 ≥ 0` and `r i 1 ≥ 0`, if `p * (1 -
(p / (p + 1)) * ∏ i, (1 - sellQuantile (r i) p)) ≤ 1` for every `p > 1`, then `2 + ∫ x in Ioi 1,
(1 - ∏ i, virtualCDF (r i) x) ≤ cStar`.

Source: Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, Proc. 51st STOC (2019), pp. 674–685;
arXiv:1811.00763v1, §3.1 (constraint (C0) and its relaxation (C2)) and §5.1 (the upper-bound
part of Theorem 1, for regular distributions); the statement for concave continuous curves with
nonnegative endpoints is derived here. -/
theorem discreteP1Objective_le_of_equalRevenue_price {n : ℕ} (r : Fin n → ℝ → ℝ)
    (hr : ∀ i, ConcaveOn ℝ (Icc 0 1) (r i)) (hc : ∀ i, ContinuousOn (r i) (Icc 0 1))
    (h0 : ∀ i, 0 ≤ r i 0) (h1 : ∀ i, 0 ≤ r i 1)
    (hprice : ∀ p > 1, p * (1 - (p / (p + 1)) * ∏ i, (1 - sellQuantile (r i) p)) ≤ 1) :
    2 + (∫ x in Ioi (1 : ℝ), (1 - ∏ i, virtualCDF (r i) x)) ≤ cStar := by
  let t := Finset.range n
  let f := onNat r
  have he (i : ℕ) (hi : i ∈ t) : f i = r ⟨i, Finset.mem_range.mp hi⟩ :=
    onNat_coe r ⟨i, Finset.mem_range.mp hi⟩
  have hr' (i : ℕ) (hi : i ∈ t) : ConcaveOn ℝ (Icc 0 1) (f i) := by
    rw [he i hi]
    exact hr _
  have hc' (i : ℕ) (hi : i ∈ t) : ContinuousOn (f i) (Icc 0 1) := by
    rw [he i hi]
    exact hc _
  have h0' (i : ℕ) (hi : i ∈ t) : 0 ≤ f i 0 := by rw [he i hi]; exact h0 _
  have h1' (i : ℕ) (hi : i ∈ t) : 0 ≤ f i 1 := by rw [he i hi]; exact h1 _
  have hprod (φ : (ℝ → ℝ) → ℝ) : (∏ i ∈ t, φ (f i)) = ∏ i, φ (r i) := by
    change (∏ i ∈ Finset.range n, φ (onNat r i)) = ∏ i, φ (r i)
    rw [Finset.prod_range]
    exact Finset.prod_congr rfl fun i _ => congrArg φ (onNat_coe r i)
  have hs (p : ℝ) (hp : 1 < p) := price_constraints_of_equalRevenue_price t f hc' h0' hp (by
    have h := hprod (fun g => 1 - sellQuantile g p)
    change (∏ i ∈ t, (1 - sellQuantile (f i) p)) = ∏ i, (1 - sellQuantile (r i) p) at h
    rw [h]
    exact hprice p hp)
  have h := discreteP1Objective_le_of_price_constraints t f hr' hc' h0' h1'
    (fun i hi p hp => (hs p hp).1 i hi) (fun p hp => (hs p hp).2)
  change 2 + (∫ x in Ioi (1 : ℝ), (1 - ∏ i ∈ t, virtualCDF (f i) x)) ≤ cStar at h
  have hCDF (x : ℝ) : (∏ i ∈ t, virtualCDF (f i) x) = ∏ i, virtualCDF (r i) x :=
    hprod (fun g => virtualCDF g x)
  simpa only [hCDF] using h

end MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum
