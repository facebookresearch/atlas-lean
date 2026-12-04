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
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! # Tests for `UnitDemandPricing`

* the buyer's choice: purchase at equality, seller-favoring ties, the cheaper item when it gives
  more utility, no purchase below price;
* one uniform item: the reserve price `1/2` earns `1/4`, and no real price earns more;
* two uniform items: `ν₁/₂ = √2 - 1`, prices `√2/2`, revenue `√2/4`, and Theorem 14;
* `U[0,1] × U[0,2]`: `ν₁/₂ = (√17 - 3)/2` and Theorem 14 at unequal prices;
* density `(2/3)(2 - t)`: `ν₁/₂ < 0`, so Theorem 14 prices at `r(0)`;
* a discontinuous density (`1/4` then `3/4`): regular, `ν₁/₂ = 2/3`, `r = 4/3`;
* a flat virtual valuation: no `ν₁/₂` exists, the generalized inverse gives price `2`;
* `F t = t²`: density vanishing at `0`, virtual valuation unbounded below, Theorem 14;
* perfectly correlated values break the product formula for `χ`.
-/

namespace MathlibExtTest.UnitDemandPricing

open MeasureTheory Set
open MathlibExt.GameTheory.MechanismDesign.SingleParameter
open MathlibExt.GameTheory.MechanismDesign.UnitDemandPricing

/-! ### The buyer's choice -/

/-- Purchase at equality: value `1`, price `1`. -/
example : Chooses (fun _ : Fin 1 => (1 : ℝ)) (fun _ => 1) 0 :=
  ⟨le_rfl, fun j hj => absurd (Subsingleton.elim j 0) hj⟩

/-- Equal utilities `3 - 1 = 4 - 2`: the seller's tie-break gives the price-`2` item. -/
example : Chooses ![(1 : ℝ), 2] ![3, 4] 1 := by
  refine ⟨by norm_num, fun j hj => ?_⟩
  fin_cases j
  · right; norm_num
  · exact absurd rfl hj

example : ¬ Chooses ![(1 : ℝ), 2] ![3, 4] 0 := by
  rintro ⟨-, h⟩
  rcases h 1 (by decide) with h1 | ⟨_, h2 | ⟨h2, _⟩⟩
  · norm_num at h1
  · norm_num at h2
  · norm_num at h2

example : revenue ![(1 : ℝ), 2] ![3, 4] = 2 := by
  have : Chooses ![(1 : ℝ), 2] ![3, 4] 1 := by
    refine ⟨by norm_num, fun j hj => ?_⟩
    fin_cases j
    · right; norm_num
    · exact absurd rfl hj
  rw [revenue_eq_of_chooses this]; rfl

/-- Both items affordable with utilities `2 > 1`: the buyer takes the cheaper item, not the
dearer one, and pays `1`. -/
example : Chooses ![(1 : ℝ), 2] ![3, 3] 0 ∧ revenue ![(1 : ℝ), 2] ![3, 3] = 1 := by
  have hc : Chooses ![(1 : ℝ), 2] ![3, 3] 0 := by
    refine ⟨by norm_num, fun j hj => ?_⟩
    fin_cases j
    · exact absurd rfl hj
    · left; norm_num
  exact ⟨hc, by rw [revenue_eq_of_chooses hc]; rfl⟩

/-- Every value below its price: no sale, revenue `0`. -/
example : revenue ![(5 : ℝ), 6] ![4, 5] = 0 :=
  revenue_eq_zero_of_forall_lt fun i => by fin_cases i <;> norm_num

/-! ### Uniform values -/

theorem virtualValue_uniform (h1 : ∫ _ in (0 : ℝ)..1, (1 : ℝ) = 1) (t : ℝ) :
    virtualValue (fun _ => (1 : ℝ)) 0 1 h1 t = 2 * t - 1 := by
  simp [virtualValue]; ring

/-- Independent uniform values on `[0, 1]` are regular. -/
theorem uniformValues (ι : Type*) :
    RegularValues (fun (_ : ι) (_ : ℝ) => (1 : ℝ)) (fun _ => 0) (fun _ => 1) where
  lt _ := zero_lt_one
  integrableOn _ := continuousOn_const.integrableOn_Icc
  pos _ _ _ := zero_lt_one
  one _ := by simp
  regular _ := fun x _ y _ hxy => by
    simp only [virtualValue_uniform]; linarith

theorem virtual_uniform {ι : Type*} (i : ι) (t : ℝ) :
    (uniformValues ι).virtual i t = 2 * t - 1 :=
  virtualValue_uniform _ t

theorem reservePrice_uniform {ι : Type*} (i : ι) {ν : ℝ} (hν : ν ∈ Ioo (-1 : ℝ) 1) :
    (uniformValues ι).reservePrice i ν = (1 + ν) / 2 := by
  refine le_antisymm ((uniformValues ι).reservePrice_le_of_mem i
    ⟨by linarith [hν.1], by linarith [hν.2]⟩ (by rw [virtual_uniform]; linarith)) ?_
  exact (uniformValues ι).le_reservePrice_of_forall i (b := fun _ => (1 : ℝ))
    (fun t _ ht => by rw [virtual_uniform] at ht; linarith) (by linarith [hν.2])

/-- Above every interior virtual value the reserve price is `max ν b`, here the virtual price. -/
example : (uniformValues Unit).reservePrice () 2 = 2 := by
  rw [(uniformValues Unit).reservePrice_eq_max () fun t ht => by
    rw [virtual_uniform]; linarith [ht.2]]
  norm_num

/-- At or below `φ(0) = -1` the reserve price is the bottom of the support. -/
example : (uniformValues Unit).reservePrice () (-3) = 0 := by
  exact (uniformValues Unit).reservePrice_eq_left () fun t ht => by
    rw [virtual_uniform]; linarith [ht.1]

theorem cdf_uniform {ι : Type*} (i : ι) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    (valueLaw (fun (_ : ι) (_ : ℝ) => (1 : ℝ)) (fun _ => 0) (fun _ => 1) i (Iio c)).toReal =
      c := by
  rw [(uniformValues ι).valueLaw_Iio_toReal i, projIcc_of_mem _ hc]
  simp

theorem noSaleProb_uniform_const (n : ℕ) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    noSaleProb (fun (_ : Fin n) (_ : ℝ) => (1 : ℝ)) (fun _ => 0) (fun _ => 1) (fun _ => c) =
      c ^ n := by
  rw [(uniformValues (Fin n)).noSaleProb_eq_prod]
  simp only [cdf_uniform _ hc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-! ### One uniform item -/

/-- The reserve price `r(0) = 1/2` earns `1/4`. -/
theorem expectedRevenue_one_item :
    expectedRevenue (fun (_ : Fin 1) (_ : ℝ) => (1 : ℝ)) (fun _ => 0) (fun _ => 1)
      (fun _ => 1 / 2) = 1 / 4 := by
  rw [(uniformValues (Fin 1)).expectedRevenue_const,
    noSaleProb_uniform_const 1 (by norm_num)]
  norm_num

/-- For one uniform item no real price earns more than `1/4` (the copies bound at virtual price
`0`, i.e. Myerson's monopoly price). -/
theorem expectedRevenue_one_item_le (q : Fin 1 → ℝ) :
    expectedRevenue (fun (_ : Fin 1) (_ : ℝ) => (1 : ℝ)) (fun _ => 0) (fun _ => 1) q ≤
      1 / 4 := by
  have h := uniformValues (Fin 1)
  have hr : (fun i => (uniformValues (Fin 1)).reservePrice i 0) = fun _ => 1 / 2 := by
    funext i; rw [reservePrice_uniform i (by norm_num)]; norm_num
  have hc := (uniformValues (Fin 1)).isVirtualCutoff_reservePrice 0
  rw [hr] at hc
  have h1 := (uniformValues (Fin 1)).expectedRevenue_le_copies q
  have h2 := (uniformValues (Fin 1)).integral_copies_le_of_cutoff le_rfl hc q
  have hacc : acceptProb (fun (_ : Fin 1) (_ : ℝ) => (1 : ℝ)) (fun _ => 0) (fun _ => 1) 0
      (1 / 2) = 1 / 2 := by
    unfold acceptProb
    rw [RegularValues.valueLaw_Ici_eq_Ioi,
      (uniformValues (Fin 1)).valueLaw_Ioi_toReal 0 ⟨by norm_num, by norm_num⟩]
    norm_num
  simp only [Finset.univ_unique, Finset.sum_singleton, zero_mul, add_zero] at h2
  rw [show (default : Fin 1) = 0 from rfl, hacc] at h2
  linarith

/-! ### Two uniform items -/

theorem half_mem : Real.sqrt 2 - 1 ∈ Ioo (-1 : ℝ) 1 := by
  have h0 : 0 < Real.sqrt 2 := by positivity
  have h2 : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  exact ⟨by linarith, by linarith⟩

theorem reservePrice_two_items (i : Fin 2) :
    (uniformValues (Fin 2)).reservePrice i (Real.sqrt 2 - 1) = Real.sqrt 2 / 2 := by
  rw [reservePrice_uniform i half_mem]; ring

/-- `ν₁/₂ = √2 - 1`: the prices `√2/2` leave both items unsold with probability `1/2`. -/
theorem noSaleProb_two_items :
    noSaleProb (fun (_ : Fin 2) (_ : ℝ) => (1 : ℝ)) (fun _ => 0) (fun _ => 1)
      (fun i => (uniformValues (Fin 2)).reservePrice i (Real.sqrt 2 - 1)) = 1 / 2 := by
  simp_rw [reservePrice_two_items]
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h0 := Real.sqrt_nonneg 2
  rw [noSaleProb_uniform_const 2 ⟨by positivity, by nlinarith⟩]
  rw [div_pow, hs]; norm_num

/-- The CHK prices `r(max(0, √2 - 1)) = (√2/2, √2/2)` earn `√2/4`. -/
theorem expectedRevenue_two_items :
    expectedRevenue (fun (_ : Fin 2) (_ : ℝ) => (1 : ℝ)) (fun _ => 0) (fun _ => 1)
      (fun i => (uniformValues (Fin 2)).reservePrice i (max 0 (Real.sqrt 2 - 1))) =
      Real.sqrt 2 / 4 := by
  have h0 : 0 ≤ Real.sqrt 2 - 1 := by
    rw [sub_nonneg, Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  rw [max_eq_right h0]
  simp_rw [reservePrice_two_items]
  rw [(uniformValues (Fin 2)).expectedRevenue_const]
  have := noSaleProb_two_items
  simp_rw [reservePrice_two_items] at this
  rw [this]; ring

/-- **Theorem 14 on two uniform items:** every real price vector earns at most `3√2/4`. -/
theorem expectedRevenue_two_items_le (q : Fin 2 → ℝ) :
    expectedRevenue (fun (_ : Fin 2) (_ : ℝ) => (1 : ℝ)) (fun _ => 0) (fun _ => 1) q ≤
      3 * (Real.sqrt 2 / 4) := by
  rw [← expectedRevenue_two_items]
  exact (uniformValues (Fin 2)).expectedRevenue_le_three_mul_reservePrice _
    noSaleProb_two_items q

/-- The unconditional strict-regularity corollary also applies. -/
example : ∃ ν₁₂ : ℝ, noSaleProb (fun (_ : Fin 2) (_ : ℝ) => (1 : ℝ)) (fun _ => 0) (fun _ => 1)
    (fun i => (uniformValues (Fin 2)).reservePrice i ν₁₂) = 1 / 2 :=
  (uniformValues (Fin 2)).exists_noSaleProb_reservePrice_eq_half fun i x _ y _ hxy => by
    rw [virtual_uniform, virtual_uniform]; linarith

/-! ### Two heterogeneous uniform items, `U[0,1] × U[0,2]` -/

/-- Uniform values on `[0, Bᵢ]`: virtual valuation `2t - Bᵢ`. -/
theorem virtualValue_uniformOn {B : ℝ} (hB : 0 < B) (h1 : ∫ _ in (0 : ℝ)..B, 1 / B = 1)
    (t : ℝ) : virtualValue (fun _ => 1 / B) 0 B h1 t = 2 * t - B := by
  simp only [virtualValue, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp
  ring

theorem uniformOn {ι : Type*} (B : ι → ℝ) (hB : ∀ i, 0 < B i) :
    RegularValues (fun i (_ : ℝ) => 1 / B i) (fun _ => 0) B where
  lt i := hB i
  integrableOn _ := continuousOn_const.integrableOn_Icc
  pos i _ _ := one_div_pos.mpr (hB i)
  one i := by simp [(hB i).ne']
  regular i := fun x _ y _ hxy => by
    rw [virtualValue_uniformOn (hB i), virtualValue_uniformOn (hB i)]
    linarith

theorem reservePrice_uniformOn {ι : Type*} {B : ι → ℝ} (hB : ∀ i, 0 < B i) (i : ι) {ν : ℝ}
    (hν : ν ∈ Ioo (-B i) (B i)) : (uniformOn B hB).reservePrice i ν = (ν + B i) / 2 := by
  have hv : ∀ t, (uniformOn B hB).virtual i t = 2 * t - B i := fun t =>
    virtualValue_uniformOn (hB i) _ t
  refine le_antisymm ((uniformOn B hB).reservePrice_le_of_mem i
    ⟨by linarith [hν.1], by linarith [hν.2]⟩ (by rw [hv]; linarith)) ?_
  exact (uniformOn B hB).le_reservePrice_of_forall i (fun t _ ht => by rw [hv] at ht; linarith)
    (by linarith [hν.2])

theorem cdf_uniformOn {ι : Type*} {B : ι → ℝ} (hB : ∀ i, 0 < B i) (i : ι) {c : ℝ}
    (hc : c ∈ Icc 0 (B i)) :
    (valueLaw (fun i (_ : ℝ) => 1 / B i) (fun _ => 0) B i (Iio c)).toReal = c / B i := by
  rw [(uniformOn B hB).valueLaw_Iio_toReal i, projIcc_of_mem _ hc]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  ring

theorem hetB_pos : ∀ i, 0 < (![1, 2] : Fin 2 → ℝ) i := by
  intro i; fin_cases i <;> norm_num

theorem sqrt17_bounds : 4 < Real.sqrt 17 ∧ Real.sqrt 17 < 5 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- `ν₁/₂ = (√17 - 3)/2` for `U[0,1] × U[0,2]`: the reserve prices `(ν + Bᵢ)/2` leave both
items unsold with probability `(ν + 1)(ν + 2)/8 = 1/2`. -/
theorem noSaleProb_het :
    noSaleProb (fun i (_ : ℝ) => 1 / (![1, 2] : Fin 2 → ℝ) i) (fun _ => 0) ![1, 2]
      (fun i => (uniformOn _ hetB_pos).reservePrice i ((Real.sqrt 17 - 3) / 2)) = 1 / 2 := by
  obtain ⟨h4, h5⟩ := sqrt17_bounds
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 17 by norm_num)
  rw [(uniformOn _ hetB_pos).noSaleProb_eq_prod, Fin.prod_univ_two]
  have hν0 : (Real.sqrt 17 - 3) / 2 ∈ Ioo (-(![1, 2] : Fin 2 → ℝ) 0) ((![1, 2] : Fin 2 → ℝ) 0) :=
    ⟨by simp; linarith, by simp; linarith⟩
  have hν1 : (Real.sqrt 17 - 3) / 2 ∈ Ioo (-(![1, 2] : Fin 2 → ℝ) 1) ((![1, 2] : Fin 2 → ℝ) 1) :=
    ⟨by simp; linarith, by simp; linarith⟩
  rw [reservePrice_uniformOn hetB_pos 0 hν0, reservePrice_uniformOn hetB_pos 1 hν1,
    cdf_uniformOn hetB_pos 0 ⟨by simp; linarith, by simp; linarith⟩,
    cdf_uniformOn hetB_pos 1 ⟨by simp; linarith, by simp; linarith⟩]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp
  nlinarith [hs]

/-- **Theorem 14 on a non-identical instance.** For `U[0,1] × U[0,2]` the prices
`r(max(0, (√17 - 3)/2)) = ((√17 - 1)/4, (√17 + 1)/4)` earn at least a third of every real
price vector. -/
theorem expectedRevenue_het_le (q : Fin 2 → ℝ) :
    expectedRevenue (fun i (_ : ℝ) => 1 / (![1, 2] : Fin 2 → ℝ) i) (fun _ => 0) ![1, 2] q ≤
      3 * expectedRevenue (fun i (_ : ℝ) => 1 / (![1, 2] : Fin 2 → ℝ) i) (fun _ => 0) ![1, 2]
        (fun i => (uniformOn _ hetB_pos).reservePrice i (max 0 ((Real.sqrt 17 - 3) / 2))) :=
  (uniformOn _ hetB_pos).expectedRevenue_le_three_mul_reservePrice _ noSaleProb_het q

/-! ### A negative `ν₁/₂`: density `(2/3)(2 - t)` on `[0, 1]` -/

theorem integral_x (t : ℝ) : ∫ x in (0 : ℝ)..t, x = t ^ 2 / 2 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => x ^ 2 / 2)
    (f' := fun x => x) (fun x _ => by simpa using HasDerivAt.div_const (hasDerivAt_pow 2 x) 2)
    (continuous_id.intervalIntegrable _ _)]
  ring

theorem cdf_dec (t : ℝ) : ∫ s in (0 : ℝ)..t, 2 / 3 * (2 - s) = 2 / 3 * (2 * t - t ^ 2 / 2) := by
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    (f := fun _ => (2 : ℝ)) (g := fun x => x) intervalIntegrable_const
    (continuous_id.intervalIntegrable 0 t)]
  simp [integral_x]
  ring

theorem one_dec : ∫ s in (0 : ℝ)..1, 2 / 3 * (2 - s) = 1 := by
  rw [cdf_dec]; norm_num

theorem virtualValue_dec {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    virtualValue (fun s => 2 / 3 * (2 - s)) 0 1 one_dec t = 3 * t / 2 - 1 + 1 / (2 * (2 - t)) := by
  have h2 : (2 : ℝ) - t ≠ 0 := by linarith [ht.2]
  simp only [virtualValue, cdf_dec]
  field_simp
  ring

/-- A decreasing density with increasing virtual valuation `3t/2 - 1 + 1/(2(2 - t))`. -/
theorem decValues :
    RegularValues (fun (_ : Fin 1) (s : ℝ) => 2 / 3 * (2 - s)) (fun _ => 0) (fun _ => 1) where
  lt _ := zero_lt_one
  integrableOn _ :=
    (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).integrableOn_Icc
  pos _ t ht := by have := ht.2; nlinarith
  one _ := one_dec
  regular _ := fun x hx y hy hxy => by
    rw [virtualValue_dec (Ioo_subset_Icc_self hx), virtualValue_dec (Ioo_subset_Icc_self hy)]
    have hx2 : 0 < 2 * (2 - x) := by linarith [hx.2]
    have hy2 : 0 < 2 * (2 - y) := by linarith [hy.2]
    have : 1 / (2 * (2 - x)) ≤ 1 / (2 * (2 - y)) :=
      one_div_le_one_div_of_le hy2 (by linarith)
    linarith

theorem dec_strict : ∀ i, StrictMonoOn (decValues.virtual i) (Ioo (0 : ℝ) 1) := by
  intro i x hx y hy hxy
  change virtualValue (fun s => 2 / 3 * (2 - s)) 0 1 one_dec x <
    virtualValue (fun s => 2 / 3 * (2 - s)) 0 1 one_dec y
  rw [virtualValue_dec (Ioo_subset_Icc_self hx), virtualValue_dec (Ioo_subset_Icc_self hy)]
  have hy2 : 0 < 2 * (2 - y) := by linarith [hy.2]
  have : 1 / (2 * (2 - x)) ≤ 1 / (2 * (2 - y)) :=
    one_div_le_one_div_of_le hy2 (by linarith)
  linarith

/-- At virtual price `0` the item goes unsold with probability more than `1/2`
(`r(0) ≥ 11/25` and `F(11/25) = 979/1875`). -/
theorem dec_noSale_zero : 1 / 2 < noSaleProb (fun (_ : Fin 1) (s : ℝ) => 2 / 3 * (2 - s))
    (fun _ => 0) (fun _ => 1) (fun i => decValues.reservePrice i 0) := by
  have hr : (11 / 25 : ℝ) ≤ decValues.reservePrice 0 0 := by
    refine decValues.le_reservePrice_of_forall 0 (b := fun _ => (1 : ℝ))
      (fun t ht h0 => ?_) (by norm_num)
    change 0 ≤ virtualValue (fun s => 2 / 3 * (2 - s)) 0 1 one_dec t at h0
    rw [virtualValue_dec (Ioo_subset_Icc_self ht)] at h0
    by_contra hlt
    push Not at hlt
    have h2 : 0 < 2 * (2 - t) := by linarith [ht.2]
    have hprod : 1 < 2 * (2 - t) * (1 - 3 * t / 2) := by nlinarith [ht.1.le]
    have : 1 / (2 * (2 - t)) < 1 - 3 * t / 2 := by
      rw [div_lt_iff₀ h2]; linarith
    linarith
  rw [decValues.noSaleProb_eq_prod, Fin.prod_univ_one]
  have hmono : (valueLaw (fun (_ : Fin 1) (s : ℝ) => 2 / 3 * (2 - s)) (fun _ => 0) (fun _ => 1)
      0 (Iio (11 / 25))).toReal ≤ (valueLaw (fun (_ : Fin 1) (s : ℝ) => 2 / 3 * (2 - s))
      (fun _ => 0) (fun _ => 1) 0 (Iio (decValues.reservePrice 0 0))).toReal := by
    have := decValues.isProbabilityMeasure 0
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Iio_subset_Iio hr))
  have hval : (valueLaw (fun (_ : Fin 1) (s : ℝ) => 2 / 3 * (2 - s)) (fun _ => 0) (fun _ => 1)
      0 (Iio (11 / 25))).toReal = 979 / 1875 := by
    rw [decValues.valueLaw_Iio_toReal 0, projIcc_of_mem _ ⟨by norm_num, by norm_num⟩]
    simp only [cdf_dec]; norm_num
  linarith

/-- Here `ν₁/₂ < 0`, so Theorem 14 prices at `r(0)` (the `ν₁/₂ < 0` branch, Lemma 13). -/
theorem dec_half_neg : ∃ ν₁₂ : ℝ, ν₁₂ < 0 ∧
    noSaleProb (fun (_ : Fin 1) (s : ℝ) => 2 / 3 * (2 - s)) (fun _ => 0) (fun _ => 1)
      (fun i => decValues.reservePrice i ν₁₂) = 1 / 2 ∧
    ∀ q, expectedRevenue (fun (_ : Fin 1) (s : ℝ) => 2 / 3 * (2 - s)) (fun _ => 0) (fun _ => 1) q
      ≤ 3 * expectedRevenue (fun (_ : Fin 1) (s : ℝ) => 2 / 3 * (2 - s)) (fun _ => 0)
        (fun _ => 1) (fun i => decValues.reservePrice i 0) := by
  obtain ⟨ν₁₂, hν, h3⟩ := decValues.exists_half_and_three_mul_of_strictMono dec_strict
  have hneg : ν₁₂ < 0 := by
    by_contra h0
    push Not at h0
    have := decValues.noSaleProb_mono fun i => decValues.reservePrice_mono i h0
    linarith [dec_noSale_zero]
  refine ⟨ν₁₂, hneg, hν, fun q => ?_⟩
  simpa [max_eq_left hneg.le] using h3 q

/-! ### A regular law with a discontinuous density -/

/-- Density `1/4` on `[0, 1]` and `3/4` on `(1, 2]`: regular, strictly increasing virtual
valuation `2t - 4` then `2t - 2`, with a jump at `1`. Not covered by a continuous-density model. -/
noncomputable def jumpDensity (t : ℝ) : ℝ := if t ≤ 1 then 1 / 4 else 3 / 4

theorem jumpDensity_mono : Monotone jumpDensity := fun x y hxy => by
  unfold jumpDensity
  by_cases h1 : x ≤ 1 <;> by_cases h2 : y ≤ 1 <;> simp only [h1, h2, ↓reduceIte] <;>
    first | (exfalso; linarith [not_le.mp h1]) | norm_num

theorem cdf_jump {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) :
    ∫ s in (0 : ℝ)..t, jumpDensity s = if t ≤ 1 then t / 4 else 1 / 4 + 3 * (t - 1) / 4 := by
  by_cases h1 : t ≤ 1
  · simp only [h1, ↓reduceIte]
    rw [intervalIntegral.integral_congr (g := fun _ => (1 / 4 : ℝ))]
    · simp; ring
    · intro s hs
      rw [uIcc_of_le ht.1] at hs
      simp [jumpDensity, hs.2.trans h1]
  · simp only [h1, ↓reduceIte]
    push Not at h1
    have hi : ∀ c d, IntervalIntegrable jumpDensity volume c d := fun _ _ =>
      jumpDensity_mono.intervalIntegrable
    have e1 : ∫ s in (0 : ℝ)..1, jumpDensity s = 1 / 4 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (1 / 4 : ℝ))]
      · simp
      · intro s hs
        rw [uIcc_of_le zero_le_one] at hs
        simp [jumpDensity, hs.2]
    have e2 : ∫ s in (1 : ℝ)..t, jumpDensity s = 3 / 4 * (t - 1) := by
      rw [intervalIntegral.integral_congr_ae (g := fun _ => (3 / 4 : ℝ))]
      · simp; ring
      · refine Filter.Eventually.of_forall fun s hs => ?_
        rw [uIoc_of_le h1.le] at hs
        simp [jumpDensity, not_le.mpr hs.1]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 1) (hi 1 t), e1, e2]
    ring

theorem one_jump : ∫ s in (0 : ℝ)..2, jumpDensity s = 1 := by
  rw [cdf_jump ⟨by norm_num, le_rfl⟩]; norm_num

theorem virtualValue_jump {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) :
    virtualValue jumpDensity 0 2 one_jump t = if t ≤ 1 then 2 * t - 4 else 2 * t - 2 := by
  simp only [virtualValue]
  rw [cdf_jump ht]
  unfold jumpDensity
  split_ifs <;> field_simp <;> ring

theorem jumpValues :
    RegularValues (fun (_ : Fin 1) => jumpDensity) (fun _ => 0) (fun _ => 2) where
  lt _ := two_pos
  integrableOn _ := (jumpDensity_mono.monotoneOn _).integrableOn_isCompact isCompact_Icc
  pos _ t _ := by unfold jumpDensity; split_ifs <;> norm_num
  one _ := one_jump
  regular _ := fun x hx y hy hxy => by
    rw [virtualValue_jump (Ioo_subset_Icc_self hx), virtualValue_jump (Ioo_subset_Icc_self hy)]
    split_ifs <;> linarith

/-- The jump case of Theorem 14: `ν₁/₂ = 2/3`, `r(2/3) = 4/3`, `χ = F(4/3) = 1/2`. -/
theorem jump_half :
    noSaleProb (fun (_ : Fin 1) => jumpDensity) (fun _ => 0) (fun _ => 2)
      (fun i => jumpValues.reservePrice i (2 / 3)) = 1 / 2 := by
  have hv : ∀ t ∈ Icc (0 : ℝ) 2, jumpValues.virtual 0 t =
      if t ≤ 1 then 2 * t - 4 else 2 * t - 2 := fun t ht => virtualValue_jump ht
  have hr : jumpValues.reservePrice 0 (2 / 3) = 4 / 3 := by
    refine le_antisymm (jumpValues.reservePrice_le_of_mem 0 (b := fun _ => (2 : ℝ))
      ⟨by norm_num, by norm_num⟩ (by rw [hv _ ⟨by norm_num, by norm_num⟩]; norm_num))
      (jumpValues.le_reservePrice_of_forall 0 (b := fun _ => (2 : ℝ))
        (fun t ht h => ?_) (by norm_num))
    rw [hv t (Ioo_subset_Icc_self ht)] at h
    split_ifs at h with h1 <;> linarith
  rw [jumpValues.noSaleProb_eq_prod, Fin.prod_univ_one, hr,
    jumpValues.valueLaw_Iio_toReal 0, projIcc_of_mem _ ⟨by norm_num, by norm_num⟩]
  simp only
  rw [cdf_jump ⟨by norm_num, by norm_num⟩]
  norm_num

theorem expectedRevenue_jump_le (q : Fin 1 → ℝ) :
    expectedRevenue (fun (_ : Fin 1) => jumpDensity) (fun _ => 0) (fun _ => 2) q ≤
      3 * expectedRevenue (fun (_ : Fin 1) => jumpDensity) (fun _ => 0) (fun _ => 2)
        (fun i => jumpValues.reservePrice i (max 0 (2 / 3))) :=
  jumpValues.expectedRevenue_le_three_mul_reservePrice _ jump_half q

/-! ### A flat virtual valuation: the paper's `ν₁/₂` does not exist -/

theorem hasDerivAt_inv_real {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ => y⁻¹) (-(x ^ 2)⁻¹) x := by
  have := (hasFDerivAt_inv' (𝕜 := ℝ) hx).hasDerivAt
  convert this using 1
  simp [ContinuousLinearMap.mulLeftRight_apply]
  ring

theorem integral_inv_sq {t : ℝ} (ht : 1 ≤ t) : ∫ s in (1 : ℝ)..t, 1 / s ^ 2 = 1 - 1 / t := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => -s⁻¹)
    (f' := fun s => 1 / s ^ 2)]
  · simp; ring
  · intro x hx
    rw [uIcc_of_le ht] at hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    have h := (hasDerivAt_inv_real hx0).neg
    convert h using 1
    · simp
  · refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le ht]
    exact continuousOn_const.div (continuousOn_id.pow 2) fun x hx => by
      have : (1 : ℝ) ≤ x := hx.1
      exact pow_ne_zero 2 (by linarith)

/-- Density `1/t²` on `[1, 4]` and `1/16` on `(4, 8]` (Reviewer A's witness): virtual valuation
`0` on `[1, 4]` and `2t - 8` on `[4, 8]`. -/
noncomputable def flatDensity (t : ℝ) : ℝ := if t ≤ 4 then 1 / t ^ 2 else 1 / 16

theorem flatDensity_antitoneOn : AntitoneOn flatDensity (Ici 1) := by
  intro x hx y hy hxy
  have hx1 : (1 : ℝ) ≤ x := hx
  unfold flatDensity
  by_cases h1 : x ≤ 4 <;> by_cases h2 : y ≤ 4 <;> simp only [h1, h2, ↓reduceIte]
  · exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by linarith) hxy 2)
  · exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  · exact absurd (hxy.trans h2) h1
  · exact le_rfl

theorem cdf_flat {t : ℝ} (ht : t ∈ Icc (1 : ℝ) 8) :
    ∫ s in (1 : ℝ)..t, flatDensity s = if t ≤ 4 then 1 - 1 / t else 3 / 4 + (t - 4) / 16 := by
  have hii : ∀ c d, 1 ≤ c → c ≤ d → IntervalIntegrable flatDensity volume c d := fun c d hc hcd =>
    (flatDensity_antitoneOn.mono (by
      rw [uIcc_of_le hcd]; exact fun x hx => hc.trans hx.1)).intervalIntegrable
  have hlow : ∀ u, 1 ≤ u → u ≤ 4 → ∫ s in (1 : ℝ)..u, flatDensity s = 1 - 1 / u := by
    intro u hu hu4
    rw [intervalIntegral.integral_congr (g := fun s => 1 / s ^ 2), integral_inv_sq hu]
    intro s hs
    rw [uIcc_of_le hu] at hs
    simp [flatDensity, hs.2.trans hu4]
  by_cases h4 : t ≤ 4
  · simp only [h4, ↓reduceIte]; exact hlow t ht.1 h4
  · simp only [h4, ↓reduceIte]
    push Not at h4
    have e2 : ∫ s in (4 : ℝ)..t, flatDensity s = (t - 4) / 16 := by
      rw [intervalIntegral.integral_congr_ae (g := fun _ => (1 / 16 : ℝ))]
      · simp; ring
      · refine Filter.Eventually.of_forall fun s hs => ?_
        rw [uIoc_of_le h4.le] at hs
        simp [flatDensity, not_le.mpr hs.1]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hii 1 4 le_rfl (by norm_num))
      (hii 4 t (by norm_num) h4.le), hlow 4 (by norm_num) le_rfl, e2]
    norm_num

theorem one_flat : ∫ s in (1 : ℝ)..8, flatDensity s = 1 := by
  rw [cdf_flat ⟨by norm_num, le_rfl⟩]; norm_num

theorem virtualValue_flat {t : ℝ} (ht : t ∈ Icc (1 : ℝ) 8) :
    virtualValue flatDensity 1 8 one_flat t = if t ≤ 4 then 0 else 2 * t - 8 := by
  have ht0 : t ≠ 0 := by linarith [ht.1]
  simp only [virtualValue]
  rw [cdf_flat ht]
  unfold flatDensity
  split_ifs <;> field_simp <;> ring

theorem flatValues :
    RegularValues (fun (_ : Fin 1) => flatDensity) (fun _ => 1) (fun _ => 8) where
  lt _ := by norm_num
  integrableOn _ := (flatDensity_antitoneOn.mono
    (show Icc (1 : ℝ) 8 ⊆ Ici 1 from fun x hx => hx.1)).integrableOn_isCompact isCompact_Icc
  pos _ t ht := by
    have : (1 : ℝ) ≤ t := ht.1.le
    unfold flatDensity; split_ifs <;> positivity
  one _ := one_flat
  regular _ := fun x hx y hy hxy => by
    rw [virtualValue_flat (Ioo_subset_Icc_self hx), virtualValue_flat (Ioo_subset_Icc_self hy)]
    split_ifs <;> linarith

theorem virtual_flat {t : ℝ} (ht : t ∈ Icc (1 : ℝ) 8) :
    flatValues.virtual 0 t = if t ≤ 4 then 0 else 2 * t - 8 :=
  virtualValue_flat ht

theorem cdfLaw_flat {c : ℝ} (hc : c ∈ Icc (1 : ℝ) 8) :
    (valueLaw (fun (_ : Fin 1) => flatDensity) (fun _ => 1) (fun _ => 8) 0 (Iio c)).toReal =
      if c ≤ 4 then 1 - 1 / c else 3 / 4 + (c - 4) / 16 := by
  rw [flatValues.valueLaw_Iio_toReal 0, projIcc_of_mem _ hc]
  exact cdf_flat hc

/-- **The paper's `ν₁/₂` does not exist here.** `χ(r(ν))` is `0` for `ν ≤ 0` and at least `3/4`
for `ν > 0`: it jumps over `1/2` at the flat piece, so Theorem 14 as stated is vacuous for this
regular law. -/
theorem flat_no_half (ν : ℝ) :
    noSaleProb (fun (_ : Fin 1) => flatDensity) (fun _ => 1) (fun _ => 8)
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
  by_cases h8 : ν ≤ 8
  · have hr : (4 : ℝ) ≤ flatValues.reservePrice 0 ν :=
      flatValues.le_reservePrice_of_forall 0 (b := fun _ => (8 : ℝ)) (fun t ht hφ => by
        rw [virtual_flat (Ioo_subset_Icc_self ht)] at hφ
        split_ifs at hφ with h4 <;> linarith) (by norm_num)
    have hmono : (valueLaw (fun (_ : Fin 1) => flatDensity) (fun _ => 1) (fun _ => 8) 0
        (Iio 4)).toReal ≤ (valueLaw (fun (_ : Fin 1) => flatDensity) (fun _ => 1) (fun _ => 8)
        0 (Iio (flatValues.reservePrice 0 ν))).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Iio_subset_Iio hr))
    rw [cdfLaw_flat ⟨by norm_num, by norm_num⟩] at hmono
    norm_num at hmono
    intro heq; linarith
  · push Not at h8
    have hr : flatValues.reservePrice 0 ν = ν := by
      rw [flatValues.reservePrice_eq_max 0 fun t ht => by
        rw [virtual_flat (Ioo_subset_Icc_self ht)]
        split_ifs <;> linarith [ht.2]]
      exact max_eq_left h8.le
    rw [hr, flatValues.valueLaw_Iio_toReal 0, projIcc_of_right_le _ h8.le, one_flat]
    norm_num

/-- **The generalized inverse repairs it.** The price `2`, inside the flat piece, posts virtual
price `0` with `χ = F(2) = 1/2`, earns `1`, and no real price earns more than `3`. -/
theorem flat_generalized (q : Fin 1 → ℝ) :
    IsVirtualCutoff flatValues 0 (fun _ => 2) ∧
      noSaleProb (fun (_ : Fin 1) => flatDensity) (fun _ => 1) (fun _ => 8) (fun _ => 2) =
        1 / 2 ∧
      expectedRevenue (fun (_ : Fin 1) => flatDensity) (fun _ => 1) (fun _ => 8)
        (fun _ => 2) = 1 ∧
      expectedRevenue (fun (_ : Fin 1) => flatDensity) (fun _ => 1) (fun _ => 8) q ≤ 3 := by
  have hc : IsVirtualCutoff flatValues 0 (fun _ => 2) := by
    refine ⟨fun _ => by norm_num, fun _ => by norm_num, fun i t ht htp => ?_,
      fun i t ht htp => ?_⟩
    · fin_cases i
      rw [virtual_flat (Ioo_subset_Icc_self ht)]
      simp only [show t ≤ 4 by linarith, ↓reduceIte, le_refl]
    · fin_cases i
      rw [virtual_flat (Ioo_subset_Icc_self ht)]
      split_ifs <;> linarith
  have hχ : noSaleProb (fun (_ : Fin 1) => flatDensity) (fun _ => 1) (fun _ => 8)
      (fun _ => 2) = 1 / 2 := by
    rw [flatValues.noSaleProb_eq_prod, Fin.prod_univ_one,
      cdfLaw_flat ⟨by norm_num, by norm_num⟩]
    norm_num
  have hR : expectedRevenue (fun (_ : Fin 1) => flatDensity) (fun _ => 1) (fun _ => 8)
      (fun _ => 2) = 1 := by
    rw [flatValues.expectedRevenue_const, hχ]; norm_num
  refine ⟨hc, hχ, hR, ?_⟩
  have := flatValues.expectedRevenue_le_three_mul_of_cutoff_half hc hχ q
  simp only [le_refl, ↓reduceIte] at this
  linarith

/-! ### A density vanishing at the bottom of the support: `F t = t²` on `[0, 1]` -/

theorem cdf_sq (t : ℝ) : ∫ s in (0 : ℝ)..t, 2 * s = t ^ 2 := by
  rw [intervalIntegral.integral_const_mul, integral_x]; ring

theorem one_sq : ∫ s in (0 : ℝ)..1, 2 * s = 1 := by rw [cdf_sq]; norm_num

/-- On the interior, `φ t = t - (1 - t²)/(2t) = 3t/2 - 1/(2t)`, which tends to `-∞` at `0`. -/
theorem virtualValue_sq {t : ℝ} (ht : 0 < t) :
    virtualValue (fun s => 2 * s) 0 1 one_sq t = 3 * t / 2 - 1 / (2 * t) := by
  simp only [virtualValue, cdf_sq]
  field_simp
  ring

theorem sq_virtual_lt {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    3 * x / 2 - 1 / (2 * x) < 3 * y / 2 - 1 / (2 * y) := by
  have : 1 / (2 * y) < 1 / (2 * x) := one_div_lt_one_div_of_lt (by positivity) (by linarith)
  linarith

/-- The density `2t` vanishes at `0`, where the virtual valuation is unbounded below; the law is
regular (monotone hazard rate) and satisfies `RegularValues`, which constrains only the
interior. -/
theorem sqValues : RegularValues (fun (_ : Fin 1) (s : ℝ) => 2 * s) (fun _ => 0) (fun _ => 1) where
  lt _ := zero_lt_one
  integrableOn _ := (continuousOn_const.mul continuousOn_id).integrableOn_Icc
  pos _ t ht := by have := ht.1; linarith
  one _ := one_sq
  regular _ := fun x hx y hy hxy => by
    rw [virtualValue_sq hx.1, virtualValue_sq hy.1]
    rcases hxy.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact (sq_virtual_lt hx.1 hlt).le

/-- Theorem 14 applies to `F t = t²`: `ν₁/₂` exists (the virtual valuation is strictly
increasing on `(0, 1)`) and `r(max 0 ν₁/₂)` is a 3-approximation. -/
theorem sq_three_mul : ∃ ν₁₂ : ℝ,
    noSaleProb (fun (_ : Fin 1) (s : ℝ) => 2 * s) (fun _ => 0) (fun _ => 1)
      (fun i => sqValues.reservePrice i ν₁₂) = 1 / 2 ∧
    ∀ q, expectedRevenue (fun (_ : Fin 1) (s : ℝ) => 2 * s) (fun _ => 0) (fun _ => 1) q ≤
      3 * expectedRevenue (fun (_ : Fin 1) (s : ℝ) => 2 * s) (fun _ => 0) (fun _ => 1)
        (fun i => sqValues.reservePrice i (max 0 ν₁₂)) :=
  sqValues.exists_half_and_three_mul_of_strictMono fun _ x hx y hy hxy => by
    change virtualValue (fun s => 2 * s) 0 1 one_sq x < virtualValue (fun s => 2 * s) 0 1 one_sq y
    rw [virtualValue_sq hx.1, virtualValue_sq hy.1]
    exact sq_virtual_lt hx.1 hxy

/-! ### Correlation breaks the product step -/

/-- Perfectly correlated values (both items worth the same uniform draw) at prices `(1/2, 1/2)`
go unsold with probability `1/2`, not the product `1/4` used by `noSaleProb_eq_prod`. -/
theorem correlated_noSale :
    (Measure.map (fun s : ℝ => fun _ : Fin 2 => s)
        (valueLaw (fun (_ : Fin 1) (_ : ℝ) => (1 : ℝ)) (fun _ => 0) (fun _ => 1) 0)
        {v : Fin 2 → ℝ | ∀ i, v i < 1 / 2}).toReal = 1 / 2 ∧
      noSaleProb (fun (_ : Fin 2) (_ : ℝ) => (1 : ℝ)) (fun _ => 0) (fun _ => 1)
        (fun _ => 1 / 2) = 1 / 4 := by
  refine ⟨?_, ?_⟩
  · have hm : Measurable fun s : ℝ => fun _ : Fin 2 => s :=
      Measurable.of_eval fun _ => measurable_id
    rw [Measure.map_apply hm (measurableSet_noSale _)]
    have : (fun s : ℝ => fun _ : Fin 2 => s) ⁻¹' {v : Fin 2 → ℝ | ∀ i, v i < 1 / 2} =
        Iio (1 / 2) := by
      ext s; simp
    rw [this, cdf_uniform 0 ⟨by norm_num, by norm_num⟩]
  · rw [noSaleProb_uniform_const 2 ⟨by norm_num, by norm_num⟩]; norm_num

/-- With zero items, every price vector makes no sale with probability one, not one half. -/
example (p : Fin 0 → ℝ) :
    noSaleProb (fun (_ : Fin 0) (_ : ℝ) ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) p = 1 ∧
      noSaleProb (fun (_ : Fin 0) (_ : ℝ) ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) p ≠ 1 / 2 := by
  rw [(uniformValues (Fin 0)).noSaleProb_eq_prod]
  norm_num

end MathlibExtTest.UnitDemandPricing
