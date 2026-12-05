/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.BulowKlempererMyerson
public import Mathlib.Tactic.NormNum

open MeasureTheory Set
open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.BulowKlemperer
open MathlibExt.GameTheory.MechanismDesign.SingleParameter (virtualValue postedPriceAlloc
  postedPricePayment monotone_postedPriceAlloc isIncentiveCompatibleOn_postedPrice
  integral_postedPricePayment_mul_density)

namespace MathlibExtTest.GameTheory.MechanismDesign.BulowKlempererMyerson

/-! ### Uniform values on `[0, 1]` -/

theorem uniform_integral_eq_one : ∫ t in (0 : ℝ)..1, (fun _ => (1 : ℝ)) t = 1 := by
  simp

theorem uniform_virtualValue (t : ℝ) :
    virtualValue (fun _ => (1 : ℝ)) 0 1 uniform_integral_eq_one t = 2 * t - 1 := by
  unfold virtualValue
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero, div_one]
  ring

theorem uniform_regular :
    MonotoneOn (virtualValue (fun _ => (1 : ℝ)) 0 1 uniform_integral_eq_one) (Icc 0 1) := by
  intro s _ t _ hst
  rw [uniform_virtualValue, uniform_virtualValue]
  linarith

theorem uniform_continuousOn : ContinuousOn (fun _ : ℝ => (1 : ℝ)) (Icc 0 1) :=
  continuousOn_const

theorem uniform_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (fun _ : ℝ => (1 : ℝ)) t := fun _ _ => one_pos

/-! ### Synthesis: Myerson's optimal auction versus one more bidder -/

/-- Against Myerson's virtual-score auction, for every number of bidders. -/
example (n : ℕ) :
    ∫ t, ∑ i, SingleItemOptimalAuction.optimalPay (fun _ : Fin n => fun _ => (1 : ℝ))
        (fun _ => 1) (fun _ => uniform_integral_eq_one) t i
        ∂(profileLaw n (fun _ => (1 : ℝ)) 1) ≤
      ∫ t, vickreyPrice t ∂(profileLaw (n + 1) (fun _ => (1 : ℝ)) 1) :=
  integral_sum_optimalPay_le_integral_vickreyPrice one_pos uniform_continuousOn uniform_pos
    uniform_integral_eq_one uniform_regular

/-- The optimal revenue over the admissible class equals Myerson's expected payments, so it is at
most the Vickrey revenue with one more bidder. -/
example (n : ℕ) :
    optimalRevenue n (fun _ => (1 : ℝ)) 1 ≤
      ∫ t, vickreyPrice t ∂(profileLaw (n + 1) (fun _ => (1 : ℝ)) 1) := by
  rw [optimalRevenue_eq_integral_sum_optimalPay one_pos uniform_continuousOn uniform_pos
    uniform_integral_eq_one uniform_regular]
  exact integral_sum_optimalPay_le_integral_vickreyPrice one_pos uniform_continuousOn uniform_pos
    uniform_integral_eq_one uniform_regular

/-- Attainment from the named results: Myerson's auction is admissible
(`SingleItemOptimalAuction.isFeasibleBICIR_optimal` with the reverse implication of
`isAdmissible_iff_isFeasibleBICIR`), and its expected payments equal the optimal revenue
(`optimalRevenue_eq_integral_sum_optimalPay`). -/
example (n : ℕ) :
    IsAdmissible (commonLaw (fun _ => (1 : ℝ)) 1) 0 1 n
        (SingleItemOptimalAuction.optimalAlloc (fun _ : Fin n => fun _ => (1 : ℝ)) (fun _ => 1)
          (fun _ => uniform_integral_eq_one))
        (SingleItemOptimalAuction.optimalPay (fun _ : Fin n => fun _ => (1 : ℝ)) (fun _ => 1)
          (fun _ => uniform_integral_eq_one)) ∧
      optimalRevenue n (fun _ => (1 : ℝ)) 1 =
        ∫ t, ∑ i, SingleItemOptimalAuction.optimalPay (fun _ : Fin n => fun _ => (1 : ℝ))
          (fun _ => 1) (fun _ => uniform_integral_eq_one) t i
          ∂(profileLaw n (fun _ => (1 : ℝ)) 1) :=
  ⟨isAdmissible_iff_isFeasibleBICIR.2
      (SingleItemOptimalAuction.isFeasibleBICIR_optimal (hf1 := fun _ => uniform_integral_eq_one)
        (fun _ => one_pos) (fun _ => uniform_continuousOn) (fun _ => uniform_pos)
        (fun _ => uniform_regular)),
    optimalRevenue_eq_integral_sum_optimalPay one_pos uniform_continuousOn uniform_pos
      uniform_integral_eq_one uniform_regular⟩

/-- The two benchmark classes coincide: the zero mechanism is feasible, BIC and interim IR. -/
example (n : ℕ) :
    SingleItemOptimalAuction.IsFeasibleBICIR (fun _ : Fin n => fun _ => (1 : ℝ)) (fun _ => 1)
      (fun _ _ => 0) (fun _ _ => 0) :=
  isAdmissible_iff_isFeasibleBICIR.1 (isAdmissible_zero _ 0 1 n)

/-! ### A false stronger comparison: the extra bidder cannot be dropped

With one uniform bidder, the posted price `1/2` is admissible and earns `1/4`, so Myerson's
auction earns at least `1/4`, while the Vickrey auction with the same single bidder earns `0`. -/

/-- The posted price `1/2` to a single bidder: allocation. -/
private noncomputable def postedAlloc (t : Fin 1 → ℝ) (i : Fin 1) : ℝ :=
  postedPriceAlloc (1 / 2) (t i)

/-- The posted price `1/2` to a single bidder: payment. -/
private noncomputable def postedPay (t : Fin 1 → ℝ) (i : Fin 1) : ℝ :=
  postedPricePayment (1 / 2) (t i)

private theorem measurable_postedPricePayment : Measurable (postedPricePayment (1 / 2)) :=
  Measurable.ite (measurableSet_Ioi : MeasurableSet {t : ℝ | (1 / 2 : ℝ) < t})
    measurable_const measurable_const

private theorem postedPricePayment_mem (s : ℝ) :
    postedPricePayment (1 / 2) s ∈ Icc (0 : ℝ) (1 / 2) := by
  unfold postedPricePayment
  split_ifs <;> norm_num

private theorem isAdmissible_posted :
    IsAdmissible (commonLaw (fun _ => (1 : ℝ)) 1) 0 1 1 postedAlloc postedPay := by
  have := isProbabilityMeasure_commonLaw one_pos uniform_continuousOn uniform_pos
    uniform_integral_eq_one
  have hb : ∀ s, ‖postedPricePayment (1 / 2) s‖ ≤ 1 / 2 := fun s => by
    have := postedPricePayment_mem s
    rw [Real.norm_eq_abs, abs_of_nonneg this.1]
    exact this.2
  have hxm : ∀ i, Measurable fun t : Fin 1 → ℝ => postedPay t i := fun i =>
    measurable_postedPricePayment.comp (measurable_pi_apply i)
  refine isAdmissible_of_ae
    (fun i => (monotone_postedPriceAlloc _).measurable.comp (measurable_pi_apply i))
    (fun t i => ?_) (fun t => ?_)
    (fun i => Integrable.of_bound (hxm i).aestronglyMeasurable (1 / 2)
      (ae_of_all _ fun t => hb _))
    (fun i s _ => Integrable.of_bound ((hxm i).comp measurable_update_left).aestronglyMeasurable
      (1 / 2) (ae_of_all _ fun t => hb _))
    (fun i => ae_of_all _ fun t => ?_) (fun i s hs => ae_of_all _ fun t => ?_)
  · unfold postedAlloc postedPriceAlloc
    split_ifs <;> norm_num
  · rw [Fin.sum_univ_one]
    unfold postedAlloc postedPriceAlloc
    split_ifs <;> norm_num
  · simp only [postedAlloc, postedPay, Function.update_self]
    exact isIncentiveCompatibleOn_postedPrice _ _ _
  · simp only [postedAlloc, postedPay, Function.update_self, postedPriceAlloc, postedPricePayment]
    split_ifs with h1
    · linarith
    · simp

private theorem integral_postedPay :
    ∫ t, ∑ i, postedPay t i ∂(profileLaw 1 (fun _ => (1 : ℝ)) 1) = 1 / 4 := by
  simp only [Fin.sum_univ_one, postedPay]
  have hmp := measurePreserving_piUnique (fun _ : Fin 1 => commonLaw (fun _ => (1 : ℝ)) 1)
  have e1 : ∫ t, postedPricePayment (1 / 2) (t 0) ∂(profileLaw 1 (fun _ => (1 : ℝ)) 1) =
      ∫ s, postedPricePayment (1 / 2) s ∂(commonLaw (fun _ => (1 : ℝ)) 1) :=
    hmp.integral_comp' (g := postedPricePayment (1 / 2))
  rw [e1]
  have e2 : commonLaw (fun _ => (1 : ℝ)) 1 = volume.restrict (Icc (0 : ℝ) 1) := by
    simp only [commonLaw, SingleParameter.valueLaw, ENNReal.ofReal_one]
    exact withDensity_one
  rw [e2, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have h := integral_postedPricePayment_mul_density (f := fun _ => (1 : ℝ)) (a := 0) (b := 1)
    (r := 1 / 2) ⟨by norm_num, by norm_num⟩ continuousOn_const uniform_integral_eq_one
  simp only [mul_one, intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h
  rw [h]
  norm_num

/-- With a single bidder the Vickrey auction earns nothing. -/
private theorem integral_vickreyPrice_one :
    ∫ t, vickreyPrice t ∂(profileLaw 1 (fun _ => (1 : ℝ)) 1) = 0 := by
  simp [vickreyPrice_fin_one]

/-- The comparison fails without the extra bidder: with one uniform bidder, Myerson's auction
earns strictly more than the Vickrey auction with the same single bidder. -/
example : ¬ ∫ t, ∑ i, SingleItemOptimalAuction.optimalPay (fun _ : Fin 1 => fun _ => (1 : ℝ))
      (fun _ => 1) (fun _ => uniform_integral_eq_one) t i ∂(profileLaw 1 (fun _ => (1 : ℝ)) 1) ≤
    ∫ t, vickreyPrice t ∂(profileLaw 1 (fun _ => (1 : ℝ)) 1) := by
  rw [← optimalRevenue_eq_integral_sum_optimalPay one_pos uniform_continuousOn uniform_pos
    uniform_integral_eq_one uniform_regular, integral_vickreyPrice_one, not_le]
  have hbdd : BddAbove {r | ∃ p x, IsAdmissible (commonLaw (fun _ => (1 : ℝ)) 1) 0 1 1 p x ∧
      ∫ t, ∑ i, x t i ∂(profileLaw 1 (fun _ => (1 : ℝ)) 1) = r} :=
    ⟨_, fun r ⟨p, x, hA, hr⟩ => hr ▸ integral_sum_pay_le_integral_vickreyPrice one_pos
      uniform_continuousOn uniform_pos uniform_integral_eq_one uniform_regular hA⟩
  have hle : (1 / 4 : ℝ) ≤ optimalRevenue 1 (fun _ => (1 : ℝ)) 1 :=
    le_csSup hbdd ⟨_, _, isAdmissible_posted, integral_postedPay⟩
  linarith

end MathlibExtTest.GameTheory.MechanismDesign.BulowKlempererMyerson
