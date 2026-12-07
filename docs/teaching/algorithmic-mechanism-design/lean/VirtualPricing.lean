/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.MechanismDesign.UnitDemandPricing
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.FDeriv.Mul

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Week 12: virtual pricing for one unit-demand buyer

Checked solutions for the Chawla–Hartline–Kleinberg part of week 12. Two fixtures:

* **Part A, the printed theorem.** Two items with independent values uniform on `[1, 3]`. The
  virtual valuation is `2t - 3`, `ν₁/₂ = 2√2 - 1`, the prices `r(ν₁/₂) = 1 + √2` leave the buyer
  without an item with probability `1/2` and earn `(1 + √2)/2`. The calibrated-reserve theorem
  bounds the revenue of every real price vector by three times that amount.
* **Part B, a flat piece.** One item with density `1/t²` on `[1, 2]` and `1/4` on `(2, 4]`:
  virtual valuation `0` on `[1, 2]` and `2t - 4` on `[2, 4]`. The no-sale probability of
  `r(ν)` is `0` for `ν ≤ 0` and above `1/2` for `ν > 0`, so the printed `ν₁/₂` does not exist;
  the cutoff `2` at the end of the flat piece has no-sale probability exactly `1/2`, and the
  generalized theorem applies.
-/

namespace AlgorithmicMechanismDesign.VirtualPricing

open MeasureTheory Set
open MathlibExt.GameTheory.MechanismDesign.SingleParameter
open MathlibExt.GameTheory.MechanismDesign.UnitDemandPricing

/-! ## Part A. Two items uniform on `[1, 3]` -/

theorem virtualValue_u13 (h1 : ∫ _ in (1 : ℝ)..3, (1 / 2 : ℝ) = 1) (t : ℝ) :
    virtualValue (fun _ => (1 / 2 : ℝ)) 1 3 h1 t = 2 * t - 3 := by
  simp [virtualValue]; ring

/-- Independent values uniform on `[1, 3]` are regular. -/
theorem u13 (ι : Type*) :
    RegularValues (fun (_ : ι) (_ : ℝ) => (1 / 2 : ℝ)) (fun _ => 1) (fun _ => 3) where
  lt _ := by norm_num
  integrableOn _ := continuousOn_const.integrableOn_Icc
  pos _ _ _ := by norm_num
  one _ := by simp; norm_num
  regular _ := fun x _ y _ hxy => by
    simp only [virtualValue_u13]; linarith

theorem virtual_u13 {ι : Type*} (i : ι) (t : ℝ) : (u13 ι).virtual i t = 2 * t - 3 :=
  virtualValue_u13 _ t

/-- On the range `(-1, 3)` of interior virtual values, `r(ν) = (ν + 3)/2`. -/
theorem reservePrice_u13 {ι : Type*} (i : ι) {ν : ℝ} (hν : ν ∈ Ioo (-1 : ℝ) 3) :
    (u13 ι).reservePrice i ν = (ν + 3) / 2 := by
  refine le_antisymm ((u13 ι).reservePrice_le_of_mem i
    ⟨by linarith [hν.1], by linarith [hν.2]⟩ (by rw [virtual_u13]; linarith)) ?_
  exact (u13 ι).le_reservePrice_of_forall i (b := fun _ => (3 : ℝ))
    (fun t _ ht => by rw [virtual_u13] at ht; linarith) (by linarith [hν.2])

theorem cdf_u13 {ι : Type*} (i : ι) {c : ℝ} (hc : c ∈ Icc (1 : ℝ) 3) :
    (valueLaw (fun (_ : ι) (_ : ℝ) => (1 / 2 : ℝ)) (fun _ => 1) (fun _ => 3) i (Iio c)).toReal =
      (c - 1) / 2 := by
  rw [(u13 ι).valueLaw_Iio_toReal i, projIcc_of_mem _ hc]
  simp; ring

theorem noSaleProb_u13 {c : ℝ} (hc : c ∈ Icc (1 : ℝ) 3) :
    noSaleProb (fun (_ : Fin 2) (_ : ℝ) => (1 / 2 : ℝ)) (fun _ => 1) (fun _ => 3) (fun _ => c) =
      ((c - 1) / 2) ^ 2 := by
  rw [(u13 (Fin 2)).noSaleProb_eq_prod]
  simp only [cdf_u13 _ hc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem sqrt_two_bounds : 1 < √2 ∧ √2 < 2 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- The virtual price `ν₁/₂ = 2√2 - 1` posts `1 + √2` on both items. -/
theorem reservePrice_half (i : Fin 2) : (u13 (Fin 2)).reservePrice i (2 * √2 - 1) = 1 + √2 := by
  rw [reservePrice_u13 i ⟨by linarith [sqrt_two_bounds.1], by linarith [sqrt_two_bounds.2]⟩]
  ring

/-- **`ν₁/₂` for this fixture.** The prices `r(2√2 - 1)` leave the buyer without an item with
probability `((√2)/2)² = 1/2`. -/
theorem noSaleProb_half :
    noSaleProb (fun (_ : Fin 2) (_ : ℝ) => (1 / 2 : ℝ)) (fun _ => 1) (fun _ => 3)
      (fun i => (u13 (Fin 2)).reservePrice i (2 * √2 - 1)) = 1 / 2 := by
  simp_rw [reservePrice_half]
  rw [noSaleProb_u13 ⟨by linarith [sqrt_two_bounds.1], by linarith [sqrt_two_bounds.2]⟩]
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  ring_nf
  rw [hs]; norm_num

/-- The CHK prices `r(max(0, ν₁/₂))` earn `(1 + √2)/2`. -/
theorem expectedRevenue_half :
    expectedRevenue (fun (_ : Fin 2) (_ : ℝ) => (1 / 2 : ℝ)) (fun _ => 1) (fun _ => 3)
      (fun i => (u13 (Fin 2)).reservePrice i (max 0 (2 * √2 - 1))) = (1 + √2) / 2 := by
  rw [max_eq_right (by linarith [sqrt_two_bounds.1])]
  have h := noSaleProb_half
  simp_rw [reservePrice_half] at h ⊢
  rw [(u13 (Fin 2)).expectedRevenue_const, h]
  ring

/-- **CHK Theorem 14 as printed, on this fixture.** Every real price vector earns at most three
times the revenue `(1 + √2)/2` of the prices `r(max(0, ν₁/₂))`. The values are nonnegative, as
the paper assumes. -/
theorem chk_on_u13 (q : Fin 2 → ℝ) :
    expectedRevenue (fun (_ : Fin 2) (_ : ℝ) => (1 / 2 : ℝ)) (fun _ => 1) (fun _ => 3) q ≤
      3 * ((1 + √2) / 2) := by
  rw [← expectedRevenue_half]
  exact (u13 (Fin 2)).expectedRevenue_le_three_mul_reservePrice _ noSaleProb_half q

/-- The strictly increasing case of the library supplies `ν₁/₂` without computing it. -/
theorem strict_on_u13 :
    ∃ ν₁₂ : ℝ, noSaleProb (fun (_ : Fin 2) (_ : ℝ) => (1 / 2 : ℝ)) (fun _ => 1) (fun _ => 3)
        (fun i => (u13 (Fin 2)).reservePrice i ν₁₂) = 1 / 2 ∧
      ∀ q, expectedRevenue (fun (_ : Fin 2) (_ : ℝ) => (1 / 2 : ℝ)) (fun _ => 1) (fun _ => 3) q ≤
        3 * expectedRevenue (fun (_ : Fin 2) (_ : ℝ) => (1 / 2 : ℝ)) (fun _ => 1) (fun _ => 3)
          (fun i => (u13 (Fin 2)).reservePrice i (max 0 ν₁₂)) :=
  (u13 (Fin 2)).exists_half_and_three_mul_of_strictMono fun i x _ y _ hxy => by
    rw [virtual_u13, virtual_u13]; linarith

/-! ## Part B. A flat virtual valuation -/

theorem hasDerivAt_neg_inv {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ => -y⁻¹) (1 / x ^ 2) x := by
  have := ((hasFDerivAt_inv' (𝕜 := ℝ) hx).hasDerivAt).neg
  convert this using 1
  simp [ContinuousLinearMap.mulLeftRight_apply]
  ring

theorem integral_inv_sq {t : ℝ} (ht : 1 ≤ t) : ∫ s in (1 : ℝ)..t, 1 / s ^ 2 = 1 - 1 / t := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => -s⁻¹)
    (f' := fun s => 1 / s ^ 2)]
  · simp; ring
  · intro x hx
    rw [uIcc_of_le ht] at hx
    exact hasDerivAt_neg_inv (by linarith [hx.1])
  · refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le ht]
    exact continuousOn_const.div (continuousOn_id.pow 2) fun x hx => by
      have : (1 : ℝ) ≤ x := hx.1
      exact pow_ne_zero 2 (by linarith)

/-- Density `1/t²` on `[1, 2]`, then `1/4` on `(2, 4]`. -/
noncomputable def flat (t : ℝ) : ℝ := if t ≤ 2 then 1 / t ^ 2 else 1 / 4

theorem flat_antitoneOn : AntitoneOn flat (Ici 1) := by
  intro x hx y hy hxy
  have hx1 : (1 : ℝ) ≤ x := hx
  unfold flat
  by_cases h1 : x ≤ 2 <;> by_cases h2 : y ≤ 2 <;> simp only [h1, h2, ↓reduceIte]
  · exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by linarith) hxy 2)
  · exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  · exact absurd (hxy.trans h2) h1
  · exact le_rfl

theorem cdf_flat {t : ℝ} (ht : t ∈ Icc (1 : ℝ) 4) :
    ∫ s in (1 : ℝ)..t, flat s = if t ≤ 2 then 1 - 1 / t else 1 / 2 + (t - 2) / 4 := by
  have hii : ∀ c d, 1 ≤ c → c ≤ d → IntervalIntegrable flat volume c d := fun c d hc hcd =>
    (flat_antitoneOn.mono (by
      rw [uIcc_of_le hcd]; exact fun x hx => hc.trans hx.1)).intervalIntegrable
  have hlow : ∀ u, 1 ≤ u → u ≤ 2 → ∫ s in (1 : ℝ)..u, flat s = 1 - 1 / u := by
    intro u hu hu2
    rw [intervalIntegral.integral_congr (g := fun s => 1 / s ^ 2), integral_inv_sq hu]
    intro s hs
    rw [uIcc_of_le hu] at hs
    simp [flat, hs.2.trans hu2]
  by_cases h2 : t ≤ 2
  · simp only [h2, ↓reduceIte]; exact hlow t ht.1 h2
  · simp only [h2, ↓reduceIte]
    push Not at h2
    have e2 : ∫ s in (2 : ℝ)..t, flat s = (t - 2) / 4 := by
      rw [intervalIntegral.integral_congr_ae (g := fun _ => (1 / 4 : ℝ))]
      · simp; ring
      · refine Filter.Eventually.of_forall fun s hs => ?_
        rw [uIoc_of_le h2.le] at hs
        simp [flat, not_le.mpr hs.1]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hii 1 2 le_rfl (by norm_num))
      (hii 2 t (by norm_num) h2.le), hlow 2 (by norm_num) le_rfl, e2]
    norm_num

theorem one_flat : ∫ s in (1 : ℝ)..4, flat s = 1 := by
  rw [cdf_flat ⟨by norm_num, le_rfl⟩]; norm_num

theorem virtualValue_flat {t : ℝ} (ht : t ∈ Icc (1 : ℝ) 4) :
    virtualValue flat 1 4 one_flat t = if t ≤ 2 then 0 else 2 * t - 4 := by
  have ht0 : t ≠ 0 := by linarith [ht.1]
  simp only [virtualValue]
  rw [cdf_flat ht]
  unfold flat
  split_ifs <;> field_simp <;> ring

/-- The flat law is regular: its virtual valuation `0` then `2t - 4` is nondecreasing. -/
theorem flatValues : RegularValues (fun (_ : Fin 1) => flat) (fun _ => 1) (fun _ => 4) where
  lt _ := by norm_num
  integrableOn _ := (flat_antitoneOn.mono
    (show Icc (1 : ℝ) 4 ⊆ Ici 1 from fun x hx => hx.1)).integrableOn_isCompact isCompact_Icc
  pos _ t ht := by
    have : (1 : ℝ) ≤ t := ht.1.le
    unfold flat; split_ifs <;> positivity
  one _ := one_flat
  regular _ := fun x hx y hy hxy => by
    rw [virtualValue_flat (Ioo_subset_Icc_self hx), virtualValue_flat (Ioo_subset_Icc_self hy)]
    split_ifs <;> linarith

theorem virtual_flat {t : ℝ} (ht : t ∈ Icc (1 : ℝ) 4) :
    flatValues.virtual 0 t = if t ≤ 2 then 0 else 2 * t - 4 :=
  virtualValue_flat ht

theorem cdfLaw_flat {c : ℝ} (hc : c ∈ Icc (1 : ℝ) 4) :
    (valueLaw (fun (_ : Fin 1) => flat) (fun _ => 1) (fun _ => 4) 0 (Iio c)).toReal =
      if c ≤ 2 then 1 - 1 / c else 1 / 2 + (c - 2) / 4 := by
  rw [flatValues.valueLaw_Iio_toReal 0, projIcc_of_mem _ hc]
  exact cdf_flat hc

/-- **The printed `ν₁/₂` does not exist.** For `ν ≤ 0` the reserve price is the bottom `1` and
`χ = 0`; for `0 < ν < 4` it is `(ν + 4)/2 > 2` and `χ = 1/2 + ν/8 > 1/2`; for `ν ≥ 4` nothing
sells. -/
theorem flat_no_half (ν : ℝ) :
    noSaleProb (fun (_ : Fin 1) => flat) (fun _ => 1) (fun _ => 4)
      (fun i => flatValues.reservePrice i ν) ≠ 1 / 2 := by
  have := flatValues.isProbabilityMeasure 0
  rw [flatValues.noSaleProb_eq_prod, Fin.prod_univ_one]
  by_cases h0 : ν ≤ 0
  · have hr : flatValues.reservePrice 0 ν = 1 :=
      flatValues.reservePrice_eq_left 0 fun t ht => by
        rw [virtual_flat (Ioo_subset_Icc_self ht)]
        split_ifs <;> linarith [ht.1]
    rw [hr, cdfLaw_flat ⟨le_rfl, by norm_num⟩]; norm_num
  push Not at h0
  by_cases h4 : ν < 4
  · have hr : flatValues.reservePrice 0 ν = (ν + 4) / 2 := by
      refine le_antisymm (flatValues.reservePrice_le_of_mem 0
        ⟨by linarith, by linarith⟩ ?_) ?_
      · rw [virtual_flat ⟨by linarith, by linarith⟩]
        split_ifs <;> linarith
      · exact flatValues.le_reservePrice_of_forall 0 (b := fun _ => (4 : ℝ)) (fun t ht hφ => by
          rw [virtual_flat (Ioo_subset_Icc_self ht)] at hφ
          split_ifs at hφ with h2 <;> linarith) (by linarith)
    rw [hr, cdfLaw_flat ⟨by linarith, by linarith⟩]
    split_ifs with h2
    · linarith
    · intro heq; linarith
  · push Not at h4
    have hr : flatValues.reservePrice 0 ν = ν := by
      rw [flatValues.reservePrice_eq_max 0 fun t ht => by
        rw [virtual_flat (Ioo_subset_Icc_self ht)]
        split_ifs <;> linarith [ht.2]]
      exact max_eq_left h4
    rw [hr, flatValues.valueLaw_Iio_toReal 0, projIcc_of_right_le _ h4, one_flat]
    norm_num

/-- **The generalized cutoff.** The price `2` posts virtual price `0` with `χ = F(2) = 1/2` and
earns `1`; the generalized theorem bounds every real price by `3`. -/
theorem flat_generalized (q : Fin 1 → ℝ) :
    IsVirtualCutoff flatValues 0 (fun _ => 2) ∧
      noSaleProb (fun (_ : Fin 1) => flat) (fun _ => 1) (fun _ => 4) (fun _ => 2) = 1 / 2 ∧
      expectedRevenue (fun (_ : Fin 1) => flat) (fun _ => 1) (fun _ => 4) (fun _ => 2) = 1 ∧
      expectedRevenue (fun (_ : Fin 1) => flat) (fun _ => 1) (fun _ => 4) q ≤ 3 := by
  have hc : IsVirtualCutoff flatValues 0 (fun _ => 2) := by
    refine ⟨fun _ => by norm_num, fun _ => by norm_num, fun i t ht htp => ?_,
      fun i t ht htp => ?_⟩
    · fin_cases i
      rw [virtual_flat (Ioo_subset_Icc_self ht)]
      simp only [show t ≤ 2 by linarith, ↓reduceIte, le_refl]
    · fin_cases i
      rw [virtual_flat (Ioo_subset_Icc_self ht)]
      split_ifs <;> linarith
  have hχ : noSaleProb (fun (_ : Fin 1) => flat) (fun _ => 1) (fun _ => 4) (fun _ => 2) =
      1 / 2 := by
    rw [flatValues.noSaleProb_eq_prod, Fin.prod_univ_one, cdfLaw_flat ⟨by norm_num, by norm_num⟩]
    norm_num
  have hR : expectedRevenue (fun (_ : Fin 1) => flat) (fun _ => 1) (fun _ => 4) (fun _ => 2) =
      1 := by
    rw [flatValues.expectedRevenue_const, hχ]; norm_num
  refine ⟨hc, hχ, hR, ?_⟩
  have := flatValues.expectedRevenue_le_three_mul_of_cutoff_half hc hχ q
  simp only [le_refl, ↓reduceIte] at this
  linarith

/-- A nonempty finite regular market admits half calibration; here there is one item. -/
theorem flat_exists :
    ∃ ν₁₂ : ℝ, ∃ p : Fin 1 → ℝ, IsVirtualCutoff flatValues ν₁₂ p ∧
      noSaleProb (fun (_ : Fin 1) => flat) (fun _ => 1) (fun _ => 4) p = 1 / 2 :=
  flatValues.exists_cutoff_noSaleProb_eq_half

end AlgorithmicMechanismDesign.VirtualPricing
