/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! # The tail integral of the extremal second-highest distribution

This module proves analytic facts about the function
`tailBound u = u + (1 - u) * Real.log (1 - u)`, defined for every real `u`. For `0 < A < x` and
`u = A / x ∈ (0, 1)` it equals `1 - Ψ₂(x)` with `Ψ₂(x) = (1 - A/x)(1 - log (1 - A/x))`, the
function that bounds the CDF of the second-highest value in Jin, Lu, Tang and Xiao's analysis of
anonymous reserves against anonymous pricing ("Tight revenue gaps among simple mechanisms",
*SIAM Journal on Computing*, doi:10.1137/19M126178X, §4.1 of the author version
arXiv:1804.00480v2 (2020)). That bound is motivation only: this module states and proves no
auction or distribution result, constructs no extremal value law, and does not prove that `Ψ₂`
bounds any CDF. Outside `[0, 1)` the formula follows `Real.log`'s conventions (`log 0 = 0` and
`log x = log |x|`) and is not a probability; for example `tailBound 2 = 2`.

* `hasSum_tailBound`: `tailBound u = ∑ₘ u^(m+2) / ((m+1)(m+2))` for `0 ≤ u < 1`;
* `hasSum_basel_tail`: `∑ₘ 1 / ((m+1)² (m+2)) = π²/6 - 1`;
* `lintegral_tailBound`: `∫_{x > A} tailBound (A/x) dx = A (π²/6 - 1)` for `A > 0`;
* `basel_middle`: `∫_{(a,b)} tailBound (1/x) dx ≥ π²/6 - 1 - (a - 1) - 1/b` for `1 < a < b`.
-/

open MeasureTheory Finset Real Filter Topology
open scoped ENNReal

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

/-- **The kernel `u + (1 - u) log (1 - u)`**, for every real `u`. On `[0, 1)` it is
`1 - Ψ₂(x)` in the variable `u = A / x` (see the module overview); elsewhere it uses
`Real.log`'s conventions. -/
noncomputable def tailBound (u : ℝ) : ℝ := u + (1 - u) * Real.log (1 - u)

/-- **Power series of the kernel.** For `0 ≤ u < 1`,
`tailBound u = ∑ₘ u^(m+2) / ((m+1)(m+2))`. -/
theorem hasSum_tailBound {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    HasSum (fun m : ℕ => u ^ (m + 2) / (((m : ℝ) + 1) * ((m : ℝ) + 2))) (tailBound u) := by
  have hL : HasSum (fun k : ℕ => u ^ (k + 1) / ((k : ℝ) + 1)) (-Real.log (1 - u)) :=
    Real.hasSum_pow_div_log_of_abs_lt_one (by rw [abs_of_nonneg hu0]; exact hu1)
  have hshift := (hasSum_nat_add_iff' 1).2 hL
  have hmul := hL.mul_left u
  have h := hmul.sub hshift
  convert h using 1
  · funext m
    push_cast
    field_simp
    ring
  · simp [tailBound]
    ring

lemma tailBound_nonneg {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) : 0 ≤ tailBound u :=
  (hasSum_tailBound hu0 hu1).nonneg fun m => by positivity

/-- `∑ₘ 1/((m+1)²(m+2)) = π²/6 - 1`. -/
theorem hasSum_basel_tail :
    HasSum (fun m : ℕ => 1 / (((m : ℝ) + 1) ^ 2 * ((m : ℝ) + 2))) (π ^ 2 / 6 - 1) := by
  have hz := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, div_zero, sub_zero, Nat.cast_add, Nat.cast_one] at hz
  have ht : HasSum (fun m : ℕ => 1 / (((m : ℝ) + 1) * ((m : ℝ) + 2))) 1 := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun m => by positivity)]
    have hpartial : ∀ N : ℕ, ∑ m ∈ Finset.range N, 1 / (((m : ℝ) + 1) * ((m : ℝ) + 2)) =
        1 - 1 / ((N : ℝ) + 1) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        field_simp
        ring
    simp_rw [hpartial]
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat).const_sub (1 : ℝ)
  convert hz.sub ht using 1
  funext m
  field_simp
  ring

/-- For `x > 0`, `(A/x)^(m+2) = A^(m+2) * x^(-(m+2))`. -/
private lemma div_pow_eq_rpow {A x : ℝ} (hx : 0 < x) (m : ℕ) :
    (A / x) ^ (m + 2) = A ^ (m + 2) * x ^ (-((m : ℝ) + 2)) := by
  rw [div_pow, Real.rpow_neg hx.le, div_eq_mul_inv]
  congr 2
  rw [← Real.rpow_natCast]
  push_cast
  ring_nf

private lemma integral_term {A : ℝ} (hA : 0 < A) (m : ℕ) :
    ∫ x in Set.Ioi A, (A / x) ^ (m + 2) / (((m : ℝ) + 1) * ((m : ℝ) + 2)) =
      A / (((m : ℝ) + 1) ^ 2 * ((m : ℝ) + 2)) := by
  have hcongr : ∀ x ∈ Set.Ioi A, (A / x) ^ (m + 2) / (((m : ℝ) + 1) * ((m : ℝ) + 2)) =
      (A ^ (m + 2) / (((m : ℝ) + 1) * ((m : ℝ) + 2))) * x ^ (-((m : ℝ) + 2)) := by
    intro x hx
    rw [div_pow_eq_rpow (hA.trans hx)]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_Ioi_rpow_of_lt (by linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]) hA]
  have h1 : -((m : ℝ) + 2) + 1 = -((m : ℝ) + 1) := by ring
  rw [h1, Real.rpow_neg hA.le]
  have h2 : A ^ ((m : ℝ) + 1) = A ^ (m + 1) := by
    rw [← Real.rpow_natCast]; push_cast; ring_nf
  rw [h2]
  have hA' : A ^ (m + 1) ≠ 0 := pow_ne_zero _ hA.ne'
  field_simp
  ring

private lemma integrable_term {A : ℝ} (hA : 0 < A) (m : ℕ) :
    IntegrableOn (fun x => (A / x) ^ (m + 2) / (((m : ℝ) + 1) * ((m : ℝ) + 2)))
      (Set.Ioi A) := by
  have hint : IntegrableOn (fun x : ℝ => (A ^ (m + 2) / (((m : ℝ) + 1) * ((m : ℝ) + 2))) *
      x ^ (-((m : ℝ) + 2))) (Set.Ioi A) := ((integrableOn_Ioi_rpow_of_lt (a := -((m : ℝ) + 2))
    (by linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]) hA).const_mul
      (A ^ (m + 2) / (((m : ℝ) + 1) * ((m : ℝ) + 2))))
  refine hint.congr_fun (fun x hx => ?_) measurableSet_Ioi
  rw [div_pow_eq_rpow (hA.trans hx)]
  ring

lemma basel_sub_one_nonneg : 0 ≤ π ^ 2 / 6 - 1 := by
  have := Real.pi_gt_three
  nlinarith

/-- **The tail integral.** For `A > 0`, the lower Lebesgue integral over `x > A` of
`tailBound (A / x)`, taken in `ℝ≥0∞`, is `A (π²/6 - 1)`:
`∫⁻ x in Ioi A, ofReal (tailBound (A / x)) = ofReal (A (π²/6 - 1))`. On this range
`A / x ∈ (0, 1)`, so the integrand is `1 - Ψ₂(x)`. -/
theorem lintegral_tailBound {A : ℝ} (hA : 0 < A) :
    ∫⁻ x in Set.Ioi A, ENNReal.ofReal (tailBound (A / x)) =
      ENNReal.ofReal (A * (π ^ 2 / 6 - 1)) := by
  set a : ℕ → ℝ → ℝ := fun m x => (A / x) ^ (m + 2) / (((m : ℝ) + 1) * ((m : ℝ) + 2))
  have hu : ∀ x ∈ Set.Ioi A, 0 ≤ A / x ∧ A / x < 1 := fun x hx =>
    ⟨div_nonneg hA.le (hA.trans hx).le, (div_lt_one (hA.trans hx)).2 hx⟩
  have hcongr : ∀ x ∈ Set.Ioi A,
      ENNReal.ofReal (tailBound (A / x)) = ∑' m, ENNReal.ofReal (a m x) := by
    intro x hx
    obtain ⟨h0, h1⟩ := hu x hx
    have hs := hasSum_tailBound h0 h1
    rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) hs.summable]
  rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
    lintegral_tsum (fun m => by
      refine (ENNReal.measurable_ofReal.comp ?_).aemeasurable
      exact ((measurable_const.div measurable_id).pow_const _).div_const _)]
  have hterm : ∀ m, ∫⁻ x in Set.Ioi A, ENNReal.ofReal (a m x) =
      ENNReal.ofReal (A * (1 / (((m : ℝ) + 1) ^ 2 * ((m : ℝ) + 2)))) := by
    intro m
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_term hA m)]
    · rw [integral_term hA m]; ring_nf
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun x hx => ?_)
      have := (hu x hx).1
      positivity
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity)
    ((hasSum_basel_tail.mul_left A).summable), (hasSum_basel_tail.mul_left A).tsum_eq]

lemma tailBound_le_sq {u : ℝ} (hu1 : u < 1) : tailBound u ≤ u ^ 2 := by
  have hlog : Real.log (1 - u) ≤ -u := by
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 - u); linarith
  have := mul_le_mul_of_nonneg_left hlog (by linarith : 0 ≤ 1 - u)
  unfold tailBound; nlinarith


/-- **Truncation of the unit-scale tail integral.** For `1 < a < b`, the lower Lebesgue integral
over `t ∈ (a, b)` of `tailBound (1 / t)` (the integrand of `lintegral_tailBound` at `A = 1`) is at
least `π²/6 - 1 - (a - 1) - 1/b`, as an inequality in `ℝ≥0∞`. The left side is
`ENNReal.ofReal` of that number, so the bound says nothing when the number is negative. -/
lemma basel_middle {a b : ℝ} (ha : 1 < a) (hab : a < b) :
    ENNReal.ofReal (π ^ 2 / 6 - 1 - (a - 1) - 1 / b) ≤
      ∫⁻ t in Set.Ioo a b, ENNReal.ofReal (tailBound (1 / t)) := by
  set f : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (tailBound (1 / t))
  have hb0 : 0 < b := by linarith
  have hu : ∀ t : ℝ, 1 < t → 0 ≤ 1 / t ∧ 1 / t < 1 := fun t ht =>
    ⟨by positivity, by rw [div_lt_one (by linarith)]; exact ht⟩
  have htot : ∫⁻ t in Set.Ioi 1, f t = ENNReal.ofReal (π ^ 2 / 6 - 1) := by
    have := lintegral_tailBound (A := 1) one_pos
    rw [one_mul] at this; exact this
  have hsub : Set.Ioi (1 : ℝ) ⊆ Set.Ioc 1 a ∪ Set.Ioo a b ∪ Set.Ici b := by
    intro t ht
    simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ioo, Set.mem_Ici, Set.mem_Ioi] at ht ⊢
    by_cases h1 : t ≤ a
    · exact Or.inl (Or.inl ⟨ht, h1⟩)
    · by_cases h2 : t < b
      · exact Or.inl (Or.inr ⟨not_le.1 h1, h2⟩)
      · exact Or.inr (not_lt.1 h2)
  have hleft : ∫⁻ t in Set.Ioc 1 a, f t ≤ ENNReal.ofReal (a - 1) := by
    calc ∫⁻ t in Set.Ioc 1 a, f t ≤ ∫⁻ _ in Set.Ioc 1 a, 1 :=
          setLIntegral_mono' measurableSet_Ioc fun t ht => by
            obtain ⟨h0, h1⟩ := hu t ht.1
            refine ENNReal.ofReal_le_one.2 ((tailBound_le_sq h1).trans ?_)
            nlinarith [mul_le_mul h1.le h1.le h0 zero_le_one]
      _ = ENNReal.ofReal (a - 1) := by simp [Real.volume_Ioc]
  have hright : ∫⁻ t in Set.Ici b, f t ≤ ENNReal.ofReal (1 / b) := by
    calc ∫⁻ t in Set.Ici b, f t ≤ ∫⁻ t in Set.Ici b, ENNReal.ofReal (t ^ (-2 : ℝ)) :=
          setLIntegral_mono' measurableSet_Ici fun t ht => by
            have ht1 : 1 < t := lt_of_lt_of_le (ha.trans hab) ht
            obtain ⟨-, h1⟩ := hu t ht1
            refine ENNReal.ofReal_le_ofReal ((tailBound_le_sq h1).trans_eq ?_)
            rw [Real.rpow_neg (by linarith), Real.rpow_two, one_div, inv_pow]
      _ = ∫⁻ t in Set.Ioi b, ENNReal.ofReal (t ^ (-2 : ℝ)) :=
          setLIntegral_congr Ioi_ae_eq_Ici.symm
      _ = ENNReal.ofReal (1 / b) := by
          rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt (by norm_num) hb0)
            ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t (ht : b < t) =>
              Real.rpow_nonneg (by linarith) _)),
            integral_Ioi_rpow_of_lt (by norm_num) hb0]
          congr 1
          rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]; ring
  have key : ENNReal.ofReal (π ^ 2 / 6 - 1) ≤
      ENNReal.ofReal (a - 1) + (∫⁻ t in Set.Ioo a b, f t) + ENNReal.ofReal (1 / b) := by
    rw [← htot]
    calc ∫⁻ t in Set.Ioi 1, f t ≤ ∫⁻ t in Set.Ioc 1 a ∪ Set.Ioo a b ∪ Set.Ici b, f t :=
          lintegral_mono_set hsub
      _ ≤ (∫⁻ t in Set.Ioc 1 a ∪ Set.Ioo a b, f t) + ∫⁻ t in Set.Ici b, f t :=
          lintegral_union_le _ _ _
      _ ≤ (∫⁻ t in Set.Ioc 1 a, f t) + (∫⁻ t in Set.Ioo a b, f t) + ∫⁻ t in Set.Ici b, f t :=
          add_le_add (lintegral_union_le _ _ _) le_rfl
      _ ≤ _ := add_le_add (add_le_add hleft le_rfl) hright
  rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_sub _ (by linarith),
    tsub_le_iff_right, tsub_le_iff_right]
  calc ENNReal.ofReal (π ^ 2 / 6 - 1) ≤ _ := key
    _ = _ := by ring

end MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
