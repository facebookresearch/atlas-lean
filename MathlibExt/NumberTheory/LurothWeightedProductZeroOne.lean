/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LurothConsecutiveDigitsIntegral
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import MathlibExt.NumberTheory.LurothConsecutiveDigitsLeVolumeLurothDigitsGe
public import MathlibExt.NumberTheory.LurothConsecutiveDigitsVolumeLurothCylinder
public import MathlibExt.NumberTheory.LurothConsecutiveDigits

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted products of consecutive Lüroth digits

The zero–one law follows from the cylinder-event Borel–Cantelli theorem and two-sided
estimates for a single block. After conditioning on all but one digit of maximum weight,
truncated first moments give one logarithm for each remaining maximum weight.

-/

open MeasureTheory Filter
open scoped ENNReal

namespace MetaMathlibExt

@[expose] public section

/-- **First Lüroth digit of 1.** The first Lüroth digit of $1$ is $d_1(1) = 2$.

Source: Dmitry Kleinbock and Yuqing Zhang, *Metrical Properties of Functions of
Consecutive Digits in Lüroth Series*, INTEGERS 24 (2024), Article A67, Section 2
(definition of `d₁`). -/
theorem lurothDigit_one : lurothDigit 1 = 2 := by
  simp [lurothDigit]

/-- **First Lüroth digit of 1/2.** The first Lüroth digit of $1/2$ is $d_1(1/2) = 3$.

Source: Dmitry Kleinbock and Yuqing Zhang, *Metrical Properties of Functions of
Consecutive Digits in Lüroth Series*, INTEGERS 24 (2024), Article A67, Section 2
(definition of `d₁`). -/
theorem lurothDigit_half : lurothDigit (1 / 2) = 3 := by
  norm_num [lurothDigit]

/-- **The Lüroth map fixes 1.** The Lüroth map $L$ satisfies $L(1) = 1$.

Source: Dmitry Kleinbock and Yuqing Zhang, *Metrical Properties of Functions of
Consecutive Digits in Lüroth Series*, INTEGERS 24 (2024), Article A67, Section 2
(definition of `L`). -/
theorem lurothMap_one : lurothMap 1 = 1 := by
  norm_num [lurothMap, lurothDigit_one]

/-- **The Lüroth map at 1/2.** The Lüroth map $L$ sends $1/2$ to $1$: $L(1/2) = 1$.

Source: Dmitry Kleinbock and Yuqing Zhang, *Metrical Properties of Functions of
Consecutive Digits in Lüroth Series*, INTEGERS 24 (2024), Article A67, Section 2
(definition of `L`). -/
theorem lurothMap_half : lurothMap (1 / 2) = 1 := by
  norm_num [lurothMap, lurothDigit_half]

/-- **The Lüroth map fixes 0.** The Lüroth map $L$ satisfies $L(0) = 0$.

Source: Dmitry Kleinbock and Yuqing Zhang, *Metrical Properties of Functions of
Consecutive Digits in Lüroth Series*, INTEGERS 24 (2024), Article A67, Section 2
(definition of `L`). -/
theorem lurothMap_zero : lurothMap 0 = 0 := by
  simp [lurothMap, lurothDigit]

/-- **The Lüroth map shifts the digits.** For every real number $x$ and every $n \ge 1$, the
$n$-th Lüroth digit of $L(x)$, where $L$ is the Lüroth map, is the $(n+1)$-st Lüroth digit of
$x$: $d_n(L(x)) = d_{n+1}(x)$.

Source: Dmitry Kleinbock and Yuqing Zhang, *Metrical Properties of Functions of
Consecutive Digits in Lüroth Series*, INTEGERS 24 (2024), Article A67, Section 2
(definition of `d_n`). -/
theorem lurothDigitSeq_succ (x : ℝ) (k : ℕ) :
    lurothDigitSeq x (k + 1) = lurothDigitSeq (lurothMap x) k := by
  simp [lurothDigitSeq, Function.iterate_succ_apply]

private noncomputable abbrev unitLaw : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)

private instance : IsProbabilityMeasure unitLaw := ⟨by simp [unitLaw]⟩

private noncomputable def digitVal (x : ℝ) : ℝ := lurothDigit x

private lemma one_le_digitVal (x : ℝ) : 1 ≤ digitVal x := by
  simp [digitVal, lurothDigit]

private lemma digitVal_bounds {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    x⁻¹ ≤ digitVal x ∧ digitVal x ≤ 2 * x⁻¹ := by
  have hl := Nat.lt_floor_add_one (1 / x)
  have hu := Nat.floor_le (one_div_nonneg.2 hx.1.le)
  have h1 : 1 ≤ 1 / x := (le_div_iff₀ hx.1).2 (by simpa using hx.2)
  simp only [digitVal, lurothDigit, Nat.cast_add, Nat.cast_one, ← one_div] at *
  exact ⟨hl.le, by linarith⟩

private lemma measurable_digitVal : Measurable digitVal := by
  apply (measurable_of_countable ((↑) : ℕ → ℝ)).comp
  unfold lurothDigit
  fun_prop

private lemma mulMin (x y : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    c * min x y = min (c * x) (c * y) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, min_eq_left (mul_le_mul_of_nonneg_left h hc)]
  · rw [min_eq_right h, min_eq_right (mul_le_mul_of_nonneg_left h hc)]

private lemma front_tail (u : ℝ) (hu : 0 < u) :
    ENNReal.ofReal (min 1 u⁻¹) ≤ unitLaw {x | u ≤ digitVal x} ∧
      unitLaw {x | u ≤ digitVal x} ≤ ENNReal.ofReal (2 * min 1 u⁻¹) := by
  rw [Measure.restrict_apply' measurableSet_Ioc]
  constructor
  · calc
      _ = volume (Set.Ioc (0 : ℝ) (min 1 u⁻¹)) := by simp
      _ ≤ _ := by
        apply measure_mono
        rintro x ⟨hx, hxu⟩
        have hx' := le_min_iff.mp hxu
        have hux : u ≤ x⁻¹ := by
          rw [inv_eq_one_div, le_div_iff₀ hx]
          have h := hx'.2
          rw [inv_eq_one_div, le_div_iff₀ hu] at h
          rwa [mul_comm]
        exact ⟨hux.trans (digitVal_bounds ⟨hx, hx'.1⟩).1, hx, hx'.1⟩
  · calc
      _ ≤ volume (Set.Ioc (0 : ℝ) (2 * min 1 u⁻¹)) := by
        apply measure_mono
        rintro x ⟨huv, hx⟩
        refine ⟨hx.1, ?_⟩
        rw [mulMin _ _ (by norm_num : (0 : ℝ) ≤ 2), le_min_iff]
        refine ⟨by linarith [hx.2], ?_⟩
        have h := huv.trans (digitVal_bounds hx).2
        rw [← div_eq_mul_inv, le_div_iff₀ hx.1] at h
        rw [← div_eq_mul_inv, le_div_iff₀ hu, mul_comm]
        exact h
      _ = _ := by simp

private noncomputable def cutMoment (a z : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (min z (digitVal x ^ a)) ∂unitLaw

private lemma unit_integral_min_inv {z : ℝ} (hz : 1 ≤ z) :
    (∫ x in Set.Ioc (0 : ℝ) 1, min z x⁻¹) = 1 + Real.log z := by
  have hp : 0 < z := zero_lt_one.trans_le hz
  have hp' : 0 < z⁻¹ := inv_pos.mpr hp
  have hz' : z⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hz
  have hsmall : (∫ x in (0 : ℝ)..z⁻¹, min z x⁻¹) = 1 := by
    rw [intervalIntegral.integral_of_le hp'.le]
    calc
      _ = ∫ _ in Set.Ioc (0 : ℝ) z⁻¹, z := by
        apply setIntegral_congr_fun measurableSet_Ioc
        rintro x ⟨hx, h⟩
        apply min_eq_left
        simpa using (inv_anti₀ hx h)
      _ = 1 := by simp [hp.ne', hp'.le]
  have hbig : (∫ x in z⁻¹..1, min z x⁻¹) = Real.log z := by
    rw [intervalIntegral.integral_of_le hz']
    calc
      _ = ∫ x in Set.Ioc z⁻¹ 1, x⁻¹ := by
        apply setIntegral_congr_fun measurableSet_Ioc
        rintro x ⟨hx, _⟩
        simpa using min_eq_right (inv_anti₀ hp' hx.le)
      _ = Real.log z := by
        rw [← intervalIntegral.integral_of_le hz', integral_inv (by
          rw [Set.uIcc_of_le hz']; exact fun h => hp'.not_ge h.1)]
        simp
  rw [← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals (b := z⁻¹), hsmall, hbig]
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hp'.le]
    apply (integrableOn_const (hs := measure_Ioc_lt_top.ne)).congr_fun _ measurableSet_Ioc
    rintro x ⟨hx, h⟩
    exact (min_eq_left (by simpa using inv_anti₀ hx h)).symm
  · apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hz']
    have hinv : ContinuousOn (fun x : ℝ => x⁻¹) (Set.Icc z⁻¹ 1) :=
      continuousOn_id.inv₀ fun x hx => (hp'.trans_le hx.1).ne'
    exact hinv.congr fun x hx => min_eq_right (by simpa using inv_anti₀ hp' hx.1)

-- The digit is between the reciprocal coordinate and twice that reciprocal.
-- Integrating the truncated reciprocal is the source of the logarithm.
private lemma critical_moment {z : ℝ} (hz : 1 ≤ z) :
    ENNReal.ofReal (1 + Real.log z) ≤ cutMoment 1 z ∧
      cutMoment 1 z ≤ ENNReal.ofReal (2 * (1 + Real.log z)) := by
  have hp := zero_lt_one.trans_le hz
  let f := fun x : ℝ => min z x⁻¹
  have hnon : 0 ≤ᵐ[unitLaw] f := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
    exact le_min hp.le (inv_nonneg.2 hx.1.le)
  have hf : Integrable f unitLaw := by
    apply Integrable.mono' (g := fun _ => z) (integrable_const z)
    · fun_prop
    · filter_upwards [hnon] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg hx]
      exact min_le_left _ _
  have heq := ofReal_integral_eq_lintegral_ofReal hf hnon
  change ENNReal.ofReal (∫ x in Set.Ioc (0 : ℝ) 1, min z x⁻¹) = _ at heq
  rw [unit_integral_min_inv hz] at heq
  constructor
  · rw [heq]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
    exact ENNReal.ofReal_le_ofReal (by simpa [f] using min_le_min_left z (digitVal_bounds hx).1)
  · rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), heq, ← lintegral_const_mul]
    · apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
      rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      apply ENNReal.ofReal_le_ofReal
      simp only [Real.rpow_one, f, mulMin _ _ (by norm_num : (0 : ℝ) ≤ 2)]
      exact min_le_min (by linarith) (digitVal_bounds hx).2
    · fun_prop

private lemma subcritical_moment {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℝ, cutMoment a z ≤ ENNReal.ofReal C := by
  let g := fun x : ℝ => (2 : ℝ) ^ a * x ^ (-a)
  have hi : Integrable g unitLaw := by
    apply Integrable.const_mul
    change IntegrableOn (fun x : ℝ => x ^ (-a)) (Set.Ioc 0 1)
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
  refine ⟨1 + ‖∫ x, g x ∂unitLaw‖, by positivity, fun z => ?_⟩
  have hnon : 0 ≤ᵐ[unitLaw] g := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
    exact mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hx.1.le _)
  apply le_trans _ (ENNReal.ofReal_le_ofReal (show ∫ x, g x ∂unitLaw ≤ 1 + ‖∫ x, g x ∂unitLaw‖ by
    linarith [le_abs_self (∫ x, g x ∂unitLaw), Real.norm_eq_abs (∫ x, g x ∂unitLaw)]))
  rw [ofReal_integral_eq_lintegral_ofReal hi hnon]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
  apply ENNReal.ofReal_le_ofReal
  apply (min_le_right _ _).trans
  calc
    digitVal x ^ a ≤ (2 * x⁻¹) ^ a := Real.rpow_le_rpow (by linarith [one_le_digitVal x])
      (digitVal_bounds hx).2 ha.le
    _ = g x := by simp [g, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (inv_nonneg.2 hx.1.le),
      Real.inv_rpow hx.1.le, Real.rpow_neg hx.1.le]

private lemma cutMoment_one_le {a z : ℝ} (ha : 0 ≤ a) (hz : 1 ≤ z) : 1 ≤ cutMoment a z := by
  calc
    1 = ∫⁻ _ : ℝ, 1 ∂unitLaw := by simp
    _ ≤ _ := lintegral_mono fun x => by
      simpa only [← ENNReal.ofReal_one] using
        ENNReal.ofReal_le_ofReal (le_min hz (Real.one_le_rpow (one_le_digitVal x) ha))

private noncomputable abbrev otherLaw (k : ℕ) := Measure.pi fun _ : Fin k => unitLaw

private noncomputable def otherProd {k : ℕ} (a : Fin k → ℝ) (v : Fin k → ℝ) : ℝ :=
  ∏ i, digitVal (v i) ^ a i

private lemma one_le_otherProd {k : ℕ} (a : Fin k → ℝ) (ha : ∀ i, 0 ≤ a i) (v : Fin k → ℝ) :
    1 ≤ otherProd a v := by
  calc
    1 = ∏ _ : Fin k, (1 : ℝ) := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one)
      (fun i _ => Real.one_le_rpow (one_le_digitVal _) (ha i))

private lemma clipped_prod_upper {k : ℕ} (r : Fin k → ℝ) (hr : ∀ i, 1 ≤ r i) {z : ℝ}
    (hz : 1 ≤ z) : min z (∏ i, r i) ≤ ∏ i, min z (r i) := by
  classical
  by_cases h : ∀ i, r i ≤ z
  · simp [fun i => min_eq_right (h i)]
  · obtain ⟨j, hj⟩ := not_forall.mp h
    apply (min_le_left _ _).trans
    calc
      z = min z (r j) := (min_eq_left (le_of_not_ge hj)).symm
      _ = ∏ i, if i = j then min z (r j) else 1 := by simp
      _ ≤ ∏ i, min z (r i) := by
        apply Finset.prod_le_prod₀
        · intro i _; split
          · exact zero_le_one.trans (le_min hz (hr j))
          · exact zero_le_one
        · intro i _; split <;> rename_i h
          · subst i; rfl
          · exact le_min hz (hr i)

private lemma clipped_prod_lower {k : ℕ} (r : Fin k → ℝ) (hr : ∀ i, 1 ≤ r i) {z : ℝ}
    (hz : 1 ≤ z) : (∏ i, min (z ^ (1 / (k + 1 : ℝ))) (r i)) ≤ min z (∏ i, r i) := by
  let b := z ^ (1 / (k + 1 : ℝ))
  have hb : 1 ≤ b := Real.one_le_rpow hz (by positivity)
  have hnon (i) : 0 ≤ min b (r i) := le_min (zero_le_one.trans hb) (zero_le_one.trans (hr i))
  refine le_min ?_ (Finset.prod_le_prod₀ (fun i _ => hnon i) (fun i _ => min_le_right _ _))
  calc
    (∏ i, min b (r i)) ≤ ∏ _ : Fin k, b :=
      Finset.prod_le_prod₀ (fun i _ => hnon i) (fun i _ => min_le_left _ _)
    _ = b ^ k := by simp
    _ ≤ b ^ (k + 1) := pow_le_pow_right₀ hb (by omega)
    _ = z := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (zero_le_one.trans hz)]
      simp [(by positivity : (k + 1 : ℝ) ≠ 0)]

private noncomputable def blockMass {k : ℕ} (a : Fin k → ℝ) (z : ℝ) : ℝ≥0∞ :=
  ((otherLaw k).prod unitLaw) {p | z ≤ digitVal p.2 * otherProd a p.1}

private lemma moment_prod {k : ℕ} (a : Fin k → ℝ) (ha : ∀ i, 0 ≤ a i) {z : ℝ} (hz : 0 ≤ z) :
    (∫⁻ v, ENNReal.ofReal (∏ i, min z (digitVal (v i) ^ a i)) ∂otherLaw k) =
      ∏ i, cutMoment (a i) z := by
  let f (i : Fin k) (x : ℝ) := min z (digitVal x ^ a i)
  have hn i x : 0 ≤ f i x := le_min hz (Real.rpow_nonneg (zero_le_one.trans (one_le_digitVal _)) _)
  have hi (i) : Integrable (f i) unitLaw := by
    apply Integrable.mono' (g := fun _ => z) (integrable_const z)
    · dsimp [f]
      have := measurable_digitVal
      have := ha i
      fun_prop
    · exact Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hn i x)]; exact min_le_left _ _
  have hp := Integrable.fintype_prod (f := f) hi
  have he := ofReal_integral_eq_lintegral_ofReal hp (Filter.Eventually.of_forall fun v =>
    Finset.prod_nonneg (fun i _ => hn i (v i)))
  change (∫⁻ v, ENNReal.ofReal (∏ i, f i (v i)) ∂otherLaw k) = _
  rw [← he, integral_fintype_prod_eq_prod f, ENNReal.ofReal_prod_of_nonneg
    (fun i _ => integral_nonneg (hn i))]
  exact Finset.prod_congr rfl fun i _ => ofReal_integral_eq_lintegral_ofReal (hi i)
    (Filter.Eventually.of_forall (hn i))

-- Integrate out a maximum-weight digit. The remaining truncated product is squeezed
-- between products of one-coordinate truncations at the root threshold and at the threshold.
private lemma mass_moment_bounds {k : ℕ} (a : Fin k → ℝ) (ha : ∀ i, 0 ≤ a i) {z : ℝ}
    (hz : 1 ≤ z) :
    ENNReal.ofReal z⁻¹ * (∏ i, cutMoment (a i) (z ^ (1 / (k + 1 : ℝ)))) ≤ blockMass a z ∧
      blockMass a z ≤ ENNReal.ofReal (2 * z⁻¹) * ∏ i, cutMoment (a i) z := by
  let P := otherProd a
  have hzpos := zero_lt_one.trans_le hz
  have hP (v) : 0 < P v := zero_lt_one.trans_le (one_le_otherProd a ha v)
  have hm : MeasurableSet {p : (Fin k → ℝ) × ℝ | z ≤ digitVal p.2 * otherProd a p.1} := by
    apply measurableSet_le measurable_const
    unfold otherProd
    have := measurable_digitVal
    fun_prop
  have hsect (v : Fin k → ℝ) :
      (fun x : ℝ => (v, x)) ⁻¹' {p | z ≤ digitVal p.2 * otherProd a p.1} =
        {x | z / P v ≤ digitVal x} := by
    ext x
    exact (div_le_iff₀ (hP v)).symm
  have hmin (v) : min 1 (z / P v)⁻¹ = z⁻¹ * min z (P v) := by
    rw [mulMin _ _ (inv_nonneg.2 hzpos.le), inv_mul_cancel₀ hzpos.ne', inv_div]
    simp [div_eq_mul_inv, mul_comm]
  unfold blockMass
  rw [Measure.prod_apply hm]
  simp_rw [hsect]
  rw [← moment_prod a ha (Real.rpow_nonneg hzpos.le _), ← moment_prod a ha hzpos.le,
    ← lintegral_const_mul', ← lintegral_const_mul'] <;> try exact ENNReal.ofReal_ne_top
  constructor
  · apply lintegral_mono
    intro v
    apply le_trans _ (front_tail _ (div_pos hzpos (hP v))).1
    dsimp only
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hzpos.le), hmin]
    exact ENNReal.ofReal_le_ofReal <| mul_le_mul_of_nonneg_left
      (clipped_prod_lower _ (fun i => Real.one_le_rpow (one_le_digitVal _) (ha i)) hz)
      (inv_nonneg.2 hzpos.le)
  · apply lintegral_mono
    intro v
    apply (front_tail _ (div_pos hzpos (hP v))).2.trans
    dsimp only
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * z⁻¹), hmin, ← mul_assoc]
    exact ENNReal.ofReal_le_ofReal <| mul_le_mul_of_nonneg_left
      (clipped_prod_upper _ (fun i => Real.one_le_rpow (one_le_digitVal _) (ha i)) hz)
      (by positivity)

private lemma digitLaw {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (h : MeasurePreserving lurothDigitSeq unitLaw (Measure.infinitePi fun _ : ℕ => ν)) :
    MeasurePreserving lurothDigit unitLaw ν := by
  have he := congrArg (Measure.map (fun d : ℕ → ℕ => d 0)) h.map_eq
  rw [Measure.map_map (measurable_pi_apply _) h.measurable, Measure.infinitePi_map_eval] at he
  exact ⟨by unfold lurothDigit; fun_prop, he⟩

private lemma block_model {k : ℕ} (j : Fin (k + 1)) {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hd : MeasurePreserving lurothDigit unitLaw ν) :
    MeasurePreserving (fun p : (Fin k → ℝ) × ℝ =>
      j.insertNth (lurothDigit p.2) (fun i => lurothDigit (p.1 i)))
      ((otherLaw k).prod unitLaw) (Measure.pi fun _ : Fin (k + 1) => ν) := by
  classical
  let f (p : (Fin k → ℝ) × ℝ) : Fin (k + 1) → ℕ :=
    j.insertNth (lurothDigit p.2) (fun i => lurothDigit (p.1 i))
  have hmf : Measurable f := by
    refine measurable_pi_iff.2 fun i => ?_
    induction i using j.succAboveCases with
    | x =>
      simpa [f, Function.comp_def] using hd.measurable.comp
        (measurable_snd : Measurable (@Prod.snd (Fin k → ℝ) ℝ))
    | p i =>
      simpa [f, Function.comp_def] using hd.measurable.comp ((measurable_pi_apply i).comp
        (measurable_fst : Measurable (@Prod.fst (Fin k → ℝ) ℝ)))
  refine ⟨hmf, ?_⟩
  have hs (d : Fin (k + 1) → ℕ) :
      Measure.map f ((otherLaw k).prod unitLaw) {d} =
        (Measure.pi fun _ : Fin (k + 1) => ν) {d} := by
    rw [Measure.map_apply hmf (.of_discrete)]
    have he : f ⁻¹' {d} =
        (Set.univ.pi (fun i => lurothDigit ⁻¹' {d (j.succAbove i)})) ×ˢ
          (lurothDigit ⁻¹' {d j}) := by
      ext p
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod, Set.mem_univ_pi]
      constructor
      · intro hp
        exact ⟨fun i => by simpa [f] using congrFun hp (j.succAbove i),
          by simpa [f] using congrFun hp j⟩
      · rintro ⟨hv, hx⟩
        funext i
        induction i using j.succAboveCases with
        | x => simpa [f] using hx
        | p i => simpa [f] using hv i
    rw [he, Measure.prod_prod, Measure.pi_pi, Measure.pi_singleton]
    simp_rw [hd.measure_preimage (measurableSet_singleton _).nullMeasurableSet]
    rw [Fin.prod_univ_succAbove _ j]
    exact mul_comm _ _
  ext s _
  change (((otherLaw k).prod unitLaw).map f) s = _
  rw [← Measure.tsum_indicator_apply_singleton (((otherLaw k).prod unitLaw).map f) _ .of_discrete,
    ← Measure.tsum_indicator_apply_singleton (Measure.pi fun _ : Fin (k + 1) => ν) _ .of_discrete]
  apply tsum_congr
  intro d
  by_cases h : d ∈ s <;> simp [h, hs]

private lemma product_factor {k : ℕ} (a : Fin k → ℝ) (x : ℝ) :
    (∏ i, if a i = 1 then x else 1) = x ^ (Finset.univ.filter fun i => a i = 1).card := by
  classical
  simp [Finset.prod_ite]

private lemma mass_comparison {k : ℕ} (a : Fin k → ℝ) (ha : ∀ i, 0 < a i)
    (ha' : ∀ i, a i ≤ 1) (T c : ℝ) (hT : 0 < T) (hc : 1 < c) :
    ∃ L U : ℝ, 0 < L ∧ 0 < U ∧ ∀ u : ℝ, c ≤ u →
      let z := u ^ (1 / T)
      let p := (Finset.univ.filter fun i => a i = 1).card
      let f := Real.log u ^ p / z
      ENNReal.ofReal (L * f) ≤ blockMass a z ∧ blockMass a z ≤ ENNReal.ofReal (U * f) := by
  classical
  let p := (Finset.univ.filter fun i => a i = 1).card
  let l := (1 / T) / (k + 1 : ℝ)
  let A := 2 * (1 / Real.log c + 1 / T)
  have hl : 0 < l := by dsimp [l]; positivity
  have hA : 0 < A := by have := Real.log_pos hc; dsimp [A]; positivity
  have hCi (i : Fin k) : ∃ C : ℝ, 0 < C ∧ ∀ z, a i ≠ 1 → cutMoment (a i) z ≤ ENNReal.ofReal C := by
    by_cases hi : a i = 1
    · exact ⟨1, one_pos, fun _ hn => (hn hi).elim⟩
    · obtain ⟨C, hp, h⟩ := subcritical_moment (ha i) ((ha' i).lt_of_ne hi)
      exact ⟨C, hp, fun z _ => h z⟩
  choose C hC h_C using hCi
  let D i := if a i = 1 then A else C i
  have hD i : 0 < D i := by dsimp [D]; split <;> simp_all
  refine ⟨l ^ p, 2 * ∏ i, D i, by positivity,
    mul_pos (by norm_num) (Finset.prod_pos fun i _ => hD i), ?_⟩
  intro u hu
  let z := u ^ (1 / T)
  have hu1 := hc.trans_le hu
  have hu0 := zero_lt_one.trans hu1
  have hz : 1 ≤ z := Real.one_le_rpow hu1.le (by positivity)
  have hz0 := zero_lt_one.trans_le hz
  have hzlog : Real.log z = 1 / T * Real.log u := Real.log_rpow hu0 _
  let b := z ^ (1 / (k + 1 : ℝ))
  have hb : 1 ≤ b := Real.one_le_rpow hz (by positivity)
  have hblog : Real.log b = l * Real.log u := by
    rw [show Real.log b = _ from Real.log_rpow hz0 _, hzlog]; dsimp [l]; ring
  have hlog := Real.log_pos hu1
  have hcLog := Real.log_pos hc
  have hlogle : Real.log c ≤ Real.log u := Real.log_le_log (zero_lt_one.trans hc) hu
  have hlow i : ENNReal.ofReal (if a i = 1 then l * Real.log u else 1) ≤ cutMoment (a i) b := by
    by_cases hi : a i = 1
    · simp only [hi, ↓reduceIte, ← hblog]
      exact (ENNReal.ofReal_le_ofReal (by linarith)).trans (critical_moment hb).1
    · simpa [hi] using cutMoment_one_le (ha i).le hb
  have hupp i : cutMoment (a i) z ≤ ENNReal.ofReal (D i * (if a i = 1 then Real.log u else 1)) := by
    by_cases hi : a i = 1
    · simp only [show D i = A by simp [D, hi], hi, ↓reduceIte]
      apply (critical_moment hz).2.trans
      apply ENNReal.ofReal_le_ofReal
      have h1 : 1 ≤ (1 / Real.log c) * Real.log u := by
        rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hcLog]; simpa using hlogle
      dsimp [A]; rw [hzlog]; nlinarith
    · simpa [D, hi] using h_C i z hi
  have hn₁ i : 0 ≤ (if a i = 1 then l * Real.log u else 1) := by split <;> positivity
  have hn₂ i : 0 ≤ (if a i = 1 then Real.log u else 1) := by split <;> positivity
  obtain ⟨lower, upper⟩ := mass_moment_bounds a (fun i => (ha i).le) hz
  constructor
  · apply le_trans _ lower
    calc
      _ = ENNReal.ofReal (z⁻¹ * (∏ i, if a i = 1 then l * Real.log u else 1)) := by
        congr 1; rw [product_factor, mul_pow]; dsimp [p, z]; ring
      _ = ENNReal.ofReal z⁻¹ * (∏ i, ENNReal.ofReal (if a i = 1 then l * Real.log u else 1)) := by
        rw [ENNReal.ofReal_mul (inv_nonneg.2 hz0.le),
          ENNReal.ofReal_prod_of_nonneg (fun i _ => hn₁ i)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.prod_le_prod fun i _ => hlow i) zero_le
  · apply upper.trans
    calc
      _ ≤ ENNReal.ofReal (2 * z⁻¹) *
          (∏ i, ENNReal.ofReal (D i * (if a i = 1 then Real.log u else 1))) :=
        mul_le_mul_of_nonneg_left (Finset.prod_le_prod fun i _ => hupp i) zero_le
      _ = ENNReal.ofReal ((2 * z⁻¹) * ∏ i, D i * (if a i = 1 then Real.log u else 1)) := by
        rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * z⁻¹),
          ENNReal.ofReal_prod_of_nonneg (fun i _ => mul_nonneg (hD i).le (hn₂ i))]
      _ = _ := by congr 1; rw [Finset.prod_mul_distrib, product_factor]; dsimp [p, z]; ring

private lemma prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) (w : ℝ) :
    (∏ i ∈ s, f i) ^ w = ∏ i ∈ s, (f i ^ w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      Real.mul_rpow (hf i) (Finset.prod_nonneg (fun i _ => hf i)), ih]

private lemma event_mass {k : ℕ} (t : Fin (k + 1) → ℝ) (j : Fin (k + 1)) (hj : 0 < t j)
    (u : ℝ) (hu : 0 < u) :
    volume {x ∈ Set.Ioc (0 : ℝ) 1 | u ≤ ∏ i : Fin (k + 1), (lurothDigitSeq x i : ℝ) ^ t i} =
      blockMass (fun i => t (j.succAbove i) / t j) (u ^ (1 / t j)) := by
  classical
  obtain ⟨ν, hprob, _, hseq⟩ :=
    volume_lurothConsecutiveDigits_zero_one_integral.measurePreserving_digitSeq
  let S : Set (Fin (k + 1) → ℕ) := {d | u ≤ ∏ i, (d i : ℝ) ^ t i}
  let B : ℝ → Fin (k + 1) → ℕ := fun x i => lurothDigitSeq x (0 + i)
  let f (p : (Fin k → ℝ) × ℝ) : Fin (k + 1) → ℕ :=
    j.insertNth (lurothDigit p.2) (fun i => lurothDigit (p.1 i))
  have hms : NullMeasurableSet S (Measure.pi (fun _ => ν)) :=
    MeasurableSet.of_discrete.nullMeasurableSet
  calc
    _ = unitLaw (B ⁻¹' S) := by
      rw [Measure.restrict_apply' measurableSet_Ioc]; congr 1; ext x; simp [B, S, and_comm]
    _ = (Measure.pi fun _ : Fin (k + 1) => ν) S :=
      (measurePreserving_lurothDigitBlock hseq 0).measure_preimage hms
    _ = ((otherLaw k).prod unitLaw) (f ⁻¹' S) :=
      ((block_model j (digitLaw hseq)).measure_preimage hms).symm
    _ = _ := by
      unfold blockMass
      congr 1
      ext v
      change (u ≤ ∏ i, (f v i : ℝ) ^ t i) ↔ _
      have hpos i : 0 < (f v i : ℝ) := by
        induction i using j.succAboveCases with
        | x => simpa [f, digitVal] using (zero_lt_one.trans_le (one_le_digitVal v.2))
        | p i => simpa [f, digitVal] using (zero_lt_one.trans_le (one_le_digitVal (v.1 i)))
      have hp i := Real.rpow_pos_of_pos (hpos i) (t i)
      rw [← Real.rpow_le_rpow_iff hu.le (Finset.prod_pos (fun i _ => hp i)).le (one_div_pos.mpr hj),
        prod_rpow _ _ (fun i => (hp i).le), Fin.prod_univ_succAbove _ j]
      simp_rw [← Real.rpow_mul (hpos _).le]
      simp [f, digitVal, otherProd, div_eq_mul_inv, hj.ne']

/-- **Zero-one law for weighted products of consecutive Lüroth digits.** Let $m \ge 1$, let
$t_0, \dots, t_{m-1}$ be positive reals, let $T = \max_i t_i$ and let $\ell$ be the number of
indices $j$ with $t_j = T$. Let $(\Psi(n))_{n \ge 0}$ be a sequence of positive reals for which
there is $c > 1$ with $\Psi(n) \ge c$ for all sufficiently large $n$ (equivalently,
$\liminf_n \Psi(n) > 1$). Write $d_k(x)$ for the $k$-th Lüroth digit of $x$ and let $E$ be the
set of $x \in (0, 1]$ such that $\prod_{i=0}^{m-1} d_{n+i+1}(x)^{t_i} \ge \Psi(n)$ for
infinitely many $n$. If the series $\sum_{n \ge 0} (\log \Psi(n))^{\ell - 1} / \Psi(n)^{1/T}$
converges then $E$ has Lebesgue measure $0$, and if it diverges then $E$ has Lebesgue
measure $1$.

The paper quotes this result from Brown-Sarre, Robert and Hussain (its reference [2]).

Source: Dmitry Kleinbock and Yuqing Zhang, *Metrical Properties of Functions of
Consecutive Digits in Lüroth Series*, INTEGERS 24 (2024), Article A67, Theorem 2, with `T` and
`ℓ(t)` from (2) (`integers-2024-A67-thm-2`). -/
public theorem volume_lurothWeightedProduct_ge_zero_one {m : ℕ} (hm : 0 < m)
    (t : Fin m → ℝ) (ht : ∀ i, 0 < t i) (Ψ : ℕ → ℝ) (hΨ : ∀ n, 0 < Ψ n)
    (hlim : ∃ c : ℝ, 1 < c ∧ ∀ᶠ n in atTop, c ≤ Ψ n) :
    let T := ⨆ i, t i
    let ℓ := (Finset.univ.filter fun j => t j = T).card
    let E := {x ∈ Set.Ioc (0 : ℝ) 1 |
      ∃ᶠ n in atTop, Ψ n ≤ ∏ i : Fin m, (lurothDigitSeq x (n + i) : ℝ) ^ t i}
    (Summable (fun n => Real.log (Ψ n) ^ (ℓ - 1) / Ψ n ^ (1 / T)) → volume E = 0) ∧
      (¬ Summable (fun n => Real.log (Ψ n) ^ (ℓ - 1) / Ψ n ^ (1 / T)) → volume E = 1) := by
  classical
  obtain _ | k := m
  · omega
  let T := ⨆ i, t i
  obtain ⟨j, hj⟩ := Finite.exists_max t
  have hjT : t j = T := le_antisymm (le_ciSup (Finite.bddAbove_range _) j) (ciSup_le hj)
  have hT : 0 < T := hjT ▸ ht j
  let a (i : Fin k) := t (j.succAbove i) / T
  have ha i : 0 < a i := div_pos (ht _) hT
  have ham i : a i ≤ 1 := (div_le_one hT).2 (hjT ▸ hj _)
  let p := (Finset.univ.filter fun i => a i = 1).card
  have hcount : (Finset.univ.filter fun i => t i = T).card - 1 = p := by
    have hac i : a i = 1 ↔ t (j.succAbove i) = T := div_eq_one_iff_eq hT.ne'
    have hsum : (Finset.univ.filter fun i => t i = T).card = 1 + p := by
      calc
        _ = ∑ i, if t i = T then 1 else 0 := by simp
        _ = 1 + p := by rw [Fin.sum_univ_succAbove _ j]; simp [hjT, p, ← hac]
    omega
  obtain ⟨c, hc, he⟩ := hlim
  obtain ⟨L, U, hL, hU, hbound⟩ := mass_comparison a ha ham T c hT hc
  let g (n : ℕ) := Real.log (Ψ n) ^ p / Ψ n ^ (1 / T)
  let S (n : ℕ) : Set (Fin (k + 1) → ℕ) := {d | Ψ n ≤ ∏ i, (d i : ℝ) ^ t i}
  let B (n : ℕ) := volume {x ∈ Set.Ioc (0 : ℝ) 1 |
    Ψ n ≤ ∏ i : Fin (k + 1), (lurothDigitSeq x i : ℝ) ^ t i}
  have hfin n : B n ≠ ⊤ := by
    apply ne_top_of_le_ne_top (b := volume (Set.Ioc (0 : ℝ) 1)) (by simp)
    exact measure_mono (fun _ hx => hx.1)
  obtain ⟨N, hN⟩ := eventually_atTop.1 he
  have hg (n) : 0 ≤ g (n + N) := by
    have := Real.log_nonneg ((hc.trans_le (hN (n + N) (by omega))).le)
    exact div_nonneg (pow_nonneg ‹0 ≤ Real.log (Ψ (n + N))› p) (Real.rpow_nonneg (hΨ _).le _)
  have bounds n : L * g (n + N) ≤ (B (n + N)).toReal ∧ (B (n + N)).toReal ≤ U * g (n + N) := by
    have heq : B (n + N) = blockMass a ((Ψ (n + N)) ^ (1 / T)) := by
      simpa only [a, hjT] using event_mass t j (ht j) (Ψ (n + N)) (hΨ _)
    obtain ⟨h₁, h₂⟩ := hbound (Ψ (n + N)) (hN _ (by omega))
    rw [← heq] at h₁ h₂
    exact ⟨(ENNReal.ofReal_le_iff_le_toReal (hfin _)).1 h₁,
      (ENNReal.toReal_le_toReal (hfin _) ENNReal.ofReal_ne_top).2 h₂ |>.trans_eq
        (ENNReal.toReal_ofReal (mul_nonneg hU.le (hg _)))⟩
  have hiff : Summable g ↔ Summable fun n => (B n).toReal := by
    rw [← summable_nat_add_iff (f := g) N, ← summable_nat_add_iff (f := fun n => (B n).toReal) N]
    constructor
    · intro h
      exact Summable.of_nonneg_of_le (fun _ => ENNReal.toReal_nonneg)
        (fun n => (bounds n).2) (h.mul_left U)
    · intro h
      apply Summable.of_nonneg_of_le hg _ (h.mul_left L⁻¹)
      intro n
      rw [← div_eq_inv_mul, le_div_iff₀ hL, mul_comm]
      exact (bounds n).1
  obtain ⟨hzero, hone⟩ := volume_limsup_lurothPreimage_zero_one S
  dsimp only
  rw [hcount]
  constructor
  · intro hs
    apply hzero
    change ∑' n, B n < ⊤
    calc
      _ = ∑' n, ENNReal.ofReal (B n).toReal :=
        tsum_congr fun n => (ENNReal.ofReal_toReal (hfin n)).symm
      _ < ⊤ := (hiff.1 hs).tsum_ofReal_ne_top.lt_top
  · intro hs
    apply hone
    change ∑' n, B n = ⊤
    by_contra hf
    exact hs (hiff.2 (ENNReal.summable_toReal hf))

end

end MetaMathlibExt
