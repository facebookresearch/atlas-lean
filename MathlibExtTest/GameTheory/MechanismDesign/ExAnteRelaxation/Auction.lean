/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.Auction
import MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.Acceptance
import Mathlib.Tactic.NormNum

/-! # Independent uniform values and the ex ante relaxation -/

open MeasureTheory Set
open MathlibExt.GameTheory.MechanismDesign.SingleParameter
open MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation

/-- Two bidders, uniform on `[0, 1]`. -/
private def unif : Fin 2 → ℝ → ℝ := fun _ _ => 1
private def lo : Fin 2 → ℝ := fun _ => 0
private def hi : Fin 2 → ℝ := fun _ => 1


/-- **Client: every BIC, interim IR, ex post feasible mechanism for two uniform bidders earns
at most `1/2`.** The actual optimum is `5/12` (second price with reserve `1/2`); that value is
not derived here, so this is the relaxation bound only. -/
theorem uniformTwo_revenue_le_half {p x : (Fin 2 → ℝ) → Fin 2 → ℝ}
    (hpm : ∀ i, Measurable fun t => p t i) (hp : ∀ t i, p t i ∈ Icc (0 : ℝ) 1)
    (hfeas : ∀ t, ∑ i, p t i ≤ 1)
    (hx : ∀ i, Integrable (fun t => x t i) (Measure.pi (valueLaw unif lo hi)))
    (hIC : ∀ i, IsIncentiveCompatibleOn (interimAlloc (Measure.pi (valueLaw unif lo hi)) p i)
      (interimPayment (Measure.pi (valueLaw unif lo hi)) x i) 0 1)
    (hIR : ∀ i, 0 ≤ truthfulUtility (interimAlloc (Measure.pi (valueLaw unif lo hi)) p i)
      (interimPayment (Measure.pi (valueLaw unif lo hi)) x i) 0) :
    ∫ t, ∑ i, x t i ∂(Measure.pi (valueLaw unif lo hi)) ≤ 1 / 2 := by
  have hbdd : BddAbove (exAnteValues fun _ : Fin 2 => uniformRevenueCurve) :=
    bddAbove_exAnteValues fun _ => ⟨1 / 4, by
      rintro _ ⟨q, _, rfl⟩; exact uniformRevenueCurve_le q⟩
  have := integral_sum_payment_le_exAnteRevenue_of_regular unif lo hi
    (fun _ => zero_lt_one) (fun _ => continuousOn_const) (fun _ _ _ => zero_lt_one)
    (fun _ => by simp [unif, lo, hi]) hpm hp hfeas hx hIC hIR
    (R := fun _ => uniformRevenueCurve) (fun _ => uniform_isDensityRevenueCurve)
    (fun _ => concaveOn_uniformRevenueCurve) hbdd
  rwa [exAnteRevenue_uniformTwo] at this

-- The relaxation bound `1/2` exceeds the optimal revenue `5/12` quoted above.
example : (5 : ℝ) / 12 < 1 / 2 := by norm_num

/-- **A relaxation is not a mechanism.** Posting price `1/2` to each uniform bidder separately
realizes the ex ante point `(1/2, 1/2)`, but both bidders accept with probability `1/4`, when
two items would be sold. -/
theorem uniformTwo_both_accept :
    (Measure.pi (valueLaw unif lo hi)) (univ.pi fun _ => Ioi (1 / 2)) = 1 / 4 := by
  have : ∀ i, IsProbabilityMeasure (valueLaw unif lo hi i) := fun i =>
    isProbabilityMeasure_valueLaw zero_lt_one continuousOn_const (fun _ _ => zero_lt_one)
      (by simp [unif, lo, hi])
  rw [Measure.pi_pi]
  have h : ∀ i, valueLaw unif lo hi i (Ioi (1 / 2)) = 1 / 2 := by
    intro i
    simp only [valueLaw, unif, lo, hi, ENNReal.ofReal_one]
    rw [withDensity_apply _ measurableSet_Ioi, setLIntegral_const, one_mul,
      Measure.restrict_apply measurableSet_Ioi]
    have : Ioi (1 / 2 : ℝ) ∩ Icc 0 1 = Ioc (1 / 2) 1 := by
      ext t; simp only [mem_inter_iff, mem_Ioi, mem_Icc, mem_Ioc]
      constructor
      · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨h1, by linarith, h3⟩
    rw [this, Real.volume_Ioc]
    norm_num
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
    simp
  simp only [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp only [one_div]
  rw [pow_two, ← ENNReal.mul_inv (by simp) (by simp)]
  norm_num

/-! ### Acceptance probabilities of the uniform law -/

example {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    (valueLaw unif lo hi 0).real (Ici v) = 1 - v := by
  rw [valueLaw_real_Ici unif lo hi 0 hv continuousOn_const (fun _ _ => zero_lt_one)
    (by simp [unif, lo, hi])]
  exact uniform_survival

example : valueLaw unif lo hi 0 (Iio 0) = 0 := valueLaw_Iio_zero unif lo hi 0 le_rfl
