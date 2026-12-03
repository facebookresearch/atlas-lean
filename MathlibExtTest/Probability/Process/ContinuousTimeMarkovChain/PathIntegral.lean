/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.PathIntegral
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith

/-! # Path integral checks on a two-state, one-jump process -/

-- This file provides regression tests rather than an importable API.
set_option linter.privateModule false

open MeasureTheory ProbabilityTheory ProbabilityTheory.FiniteStatePath Set Filter Topology
open scoped NNReal

namespace FiniteStatePathTest

-- A unit-rate exponential clock is the only randomness. State 0 moves at +1, state 1 at -1.
private noncomputable def jump (s : ℝ≥0) (clock : ℝ) : Fin 2 := if clock ≤ s then 1 else 0
private def speed (i : Fin 2) (_ : Fin 1) : ℝ := if i = 0 then 1 else -1

private theorem measurable_jump : Measurable (Function.uncurry jump) :=
  measurable_const.ite (measurableSet_le measurable_snd
    (NNReal.continuous_coe.measurable.comp measurable_fst)) measurable_const

-- On [0,t], a clock that rings at a spends a time units at +1, then t-a at -1.
private theorem after_jump {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (j : Fin 1) :
    occupationIntegral jump speed t a j = 2 * a - t := by
  let f := fun s : ℝ ↦ speed (jump s.toNNReal a) j
  have h₁ : EqOn f (fun _ ↦ (1 : ℝ)) (Ioo 0 a) := by
    intro s hs
    change speed (if a ≤ (s.toNNReal : ℝ) then 1 else 0) j = 1
    rw [Real.coe_toNNReal s hs.1.le, ite_eq_right (not_le.mpr hs.2)]
    rfl
  have h₂ : EqOn f (fun _ ↦ (-1 : ℝ)) (Ioo a t) := by
    intro s hs
    change speed (if a ≤ (s.toNNReal : ℝ) then 1 else 0) j = -1
    rw [Real.coe_toNNReal s (ha.trans hs.1.le), ite_eq_left hs.1.le]
    rfl
  have integ {b c : ℝ} (hbc : b ≤ c) (z : ℝ) (h : EqOn f (fun _ ↦ z) (Ioo b c)) :
      IntervalIntegrable f volume b c := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hbc, integrableOn_Ioc_iff_integrableOn_Ioo]
    exact (integrableOn_const (hs := measure_Ioo_lt_top.ne)).congr_fun h.symm measurableSet_Ioo
  change (∫ s in 0..t, f s) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (integ ha 1 h₁) (integ hat (-1) h₂),
    intervalIntegral.integral_congr_Ioo_of_le ha h₁,
    intervalIntegral.integral_congr_Ioo_of_le hat h₂]
  simp
  ring

private theorem before_jump {a t : ℝ} (ht : 0 ≤ t) (hta : t < a) (j : Fin 1) :
    occupationIntegral jump speed t a j = t := by
  have h : EqOn (fun s : ℝ ↦ speed (jump s.toNNReal a) j) (fun _ ↦ (1 : ℝ)) (Ioo 0 t) := by
    intro s hs
    change speed (if a ≤ (s.toNNReal : ℝ) then 1 else 0) j = 1
    rw [Real.coe_toNNReal s hs.1.le, ite_eq_right (not_le.mpr (hs.2.trans hta))]
    rfl
  simp [occupationIntegral, intervalIntegral.integral_congr_Ioo_of_le ht h]

-- Inside the moving fronts only paths which have jumped contribute. Reversing either
-- velocity, forgetting the endpoint, or reversing the orthant changes these answers.
private theorem interiorCDF {t x : ℝ} (ht : 0 ≤ t) (hl : -t < x) (hu : x < t) :
    jointCDF (expMeasure 1) jump speed (t, fun _ ↦ x) 1 = 1 - Real.exp (-(t + x) / 2) ∧
    jointCDF (expMeasure 1) jump speed (t, fun _ ↦ x) 0 = 0 := by
  let μ := expMeasure 1
  have : IsProbabilityMeasure μ := isProbabilityMeasure_expMeasure one_pos
  have hc (y : ℝ) (hy : 0 ≤ y) : μ.real (Iic y) = 1 - Real.exp (-y) := by
    rw [← cdf_eq_real]
    simp [μ, cdf_expMeasure_eq one_pos, hy]
  have ha : ∀ᵐ a ∂μ, 0 < a := by
    rw [ae_iff]
    have hz := hc 0 le_rfl
    simpa [Iic, measureReal_def, ENNReal.toReal_eq_zero_iff, measure_ne_top] using hz
  constructor
  · change μ.real _ = _
    have hs : μ.real {a | jump t.toNNReal a = 1 ∧
        occupationIntegral jump speed t a ≤ fun _ ↦ x} = μ.real (Iic ((t + x) / 2)) := by
      apply measureReal_congr
      filter_upwards [ha] with a hpos
      change (_ ∧ _) ↔ a ≤ (t + x) / 2
      rw [jump, Real.coe_toNNReal t ht]
      by_cases h : a ≤ t
      · simp only [ite_eq_left h, true_and]
        constructor
        · intro he
          have hv := he (0 : Fin 1)
          rw [after_jump hpos.le h] at hv
          linarith
        · intro he j
          rw [after_jump hpos.le h]
          linarith
      · simp only [ite_eq_right h, Fin.zero_ne_one, false_and, false_iff]
        linarith
    rw [hs, hc _ (by linarith), neg_div]
  · have hs : {a | jump t.toNNReal a = 0 ∧ occupationIntegral jump speed t a ≤ fun _ ↦ x} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro a ⟨hs, hi⟩
      have h : t < a := by
        by_contra! ha
        simp [jump, Real.coe_toNNReal t ht, ha] at hs
      have hv := hi (0 : Fin 1)
      rw [before_jump ht h] at hv
      linarith
    simp [jointCDF, hs]

-- Along the receiving state's characteristic through (1,0), the interior CDF is constant
-- until a front is met. This uses the signed velocity -1, not its magnitude or the source speed.
private theorem signed_characteristic {e : ℝ} (he : |e| < 1 / 2) :
    jointCDF (expMeasure 1) jump speed (1 + e, fun _ ↦ -e) 1 =
      1 - Real.exp (-(1 : ℝ) / 2) := by
  obtain ⟨hl, hu⟩ := abs_lt.mp he
  rw [(interiorCDF (t := 1 + e) (x := -e) (by linarith) (by linarith) (by linarith)).1]
  ring_nf

-- Above the upper front the endpoint mass alone remains. Its derivative in the receiving
-- state is positive, despite that state's zero exit rate: it is precisely the incoming mass.
private theorem exteriorCDF {t x : ℝ} (ht : 0 ≤ t) (hx : t ≤ x) :
    jointCDF (expMeasure 1) jump speed (t, fun _ ↦ x) 1 = 1 - Real.exp (-t) ∧
    jointCDF (expMeasure 1) jump speed (t, fun _ ↦ x) 0 = Real.exp (-t) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hM (i : Fin 2) : speed i ≤ (fun _ ↦ (1 : ℝ)) := by
    intro j
    unfold speed
    split <;> norm_num
  have he (k : Fin 2) := jointCDF_activeCoordinates (expMeasure 1) measurable_jump speed hM ht
    (fun _ ↦ x) k
  have hmass (k : Fin 2) : jointCDF (expMeasure 1) jump speed (t, fun _ ↦ x) k =
      (expMeasure 1).real {a | (if a ≤ t then (1 : Fin 2) else 0) = k} := by
    simpa only [mul_one, not_lt.mpr hx, false_implies, implies_true, and_true, jump,
      Real.coe_toNNReal t ht] using he k
  have h₁ : {a | (if a ≤ t then (1 : Fin 2) else 0) = 1} = Iic t := by ext; simp
  have h₀ : {a | (if a ≤ t then (1 : Fin 2) else 0) = 0} = (Iic t)ᶜ := by ext; simp
  have hc : (expMeasure 1).real (Iic t) = 1 - Real.exp (-t) := by
    rw [← cdf_eq_real]
    simp [cdf_expMeasure_eq one_pos, ht]
  rw [hmass, hmass, h₁, h₀, measureReal_compl measurableSet_Iic, hc, probReal_univ]
  exact ⟨rfl, by ring⟩

/-- At time one and threshold two, the time derivative of the receiving-state CDF is the
sending-state CDF. The off-diagonal rate is one and the absorbing state's exit rate is zero. -/
private theorem incoming_flow : HasDerivAt
    (fun t ↦ jointCDF (expMeasure 1) jump speed (t, fun _ ↦ 2) 1)
    (jointCDF (expMeasure 1) jump speed (1, fun _ ↦ 2) 0) 1 := by
  rw [(exteriorCDF (t := 1) (x := 2) (by norm_num) (by norm_num)).2]
  have hd := (hasDerivAt_const (1 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (1 : ℝ)).neg.exp
  apply (by simpa [Pi.sub_def] using hd :
    HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-t)) (Real.exp (-1)) 1)
    |>.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds (show (0 : ℝ) < 1 by norm_num) (show (1 : ℝ) < 2 by norm_num)]
    with t ht using (exteriorCDF ht.1.le ht.2.le).1

-- Non-vacuity of the process hypotheses. On the one-point sample space a constant path has
-- the identity transition function and a conservative zero generator, including on unused rows.
private theorem absorbing_chain (i : Fin 2) : IsJumpChain (Measure.dirac ())
    (fun _ (_ : Unit) ↦ i) (fun _ ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  refine ⟨measurable_const, ae_of_all _ (fun _ ↦ continuous_const.isCadlag),
    fun _ ↦ ⟨by simp, by simp⟩, fun _ _ ↦ continuous_const, ⟨0, by simp⟩,
    fun _ ↦ Or.inl (by simp), ?_⟩
  refine ⟨fun _ _ ↦ 1, ?_, ?_, fun _ _ _ ↦ measurable_const, ?_⟩
  · intro s t hst u
    exact ⟨fun k ↦ by simp [Matrix.one_apply]; split <;> norm_num,
      by classical simp [Matrix.one_apply]⟩
  · intro s t hst u k A hA
    by_cases he : u = k
    · subst k
      simp
    · have h : ¬(i = u ∧ i = k) := fun ⟨h₁, h₂⟩ ↦ he (h₁.symm.trans h₂)
      simp [he, h]
  · intro s t hst u k
    simp [Matrix.one_apply]

-- Exactly on the initial orthant boundary the right trace need not be the time-zero value.
private theorem front_at_zero :
    jointCDF (Measure.dirac ()) (fun _ (_ : Unit) ↦ (0 : Fin 2)) speed (0, 0) 0 = 1 ∧
    ∀ t : ℝ, 0 < t →
      jointCDF (Measure.dirac ()) (fun _ (_ : Unit) ↦ (0 : Fin 2)) speed (t, 0) 0 = 0 := by
  constructor
  · simp [jointCDF_zero]
  · intro t ht
    have hn : ¬(fun _ : Fin 1 ↦ t) ≤ 0 := fun h ↦ (not_le.mpr ht) (h 0)
    have hL : occupationIntegral (fun _ (_ : Unit) ↦ (0 : Fin 2)) speed t () =
        fun _ ↦ t := by ext; simp [occupationIntegral, speed]
    have hnot : ¬occupationIntegral (fun _ (_ : Unit) ↦ (0 : Fin 2)) speed t () ≤ 0 := hL ▸ hn
    simp [jointCDF, hnot]

-- If a higher velocity occurs only in an unreachable state, the moving front of the
-- occupied state can lie strictly inside the region cut out by the global maximum.
private theorem unreachable_maximum :
    let X := fun _ : ℝ≥0 ↦ fun _ : Unit ↦ (1 : Fin 2)
    IsJumpChain (Measure.dirac ()) X (fun _ ↦ 0) ∧
    (∀ᵐ ω ∂Measure.dirac (), Antitone (fun t ↦ speed (X t ω))) ∧
    ¬ContinuousAt (fun x : ℝ ↦ jointCDF (Measure.dirac ()) X speed (1, fun _ ↦ x) 1) (-1) := by
  intro X
  refine ⟨absorbing_chain 1, ae_of_all _ (fun _ _ _ _ ↦ le_rfl), ?_⟩
  have hL : occupationIntegral X speed 1 () = fun _ ↦ -1 := by
    ext j
    simp [occupationIntegral, X, speed]
  have val (x : ℝ) : jointCDF (Measure.dirac ()) X speed (1, fun _ ↦ x) 1 =
      if -1 ≤ x then 1 else 0 := by
    have he : (occupationIntegral X speed 1 () ≤ fun _ ↦ x) ↔ -1 ≤ x := by
      rw [hL]
      exact ⟨fun h ↦ h 0, fun h _ ↦ h⟩
    simp [jointCDF, X, ← he, indicator_apply]
  intro hc
  have he := hc.tendsto.eventually (Ioi_mem_nhds (show (0 : ℝ) < _ by rw [val]; norm_num))
  have hl := (he.filter_mono (nhdsWithin_le_nhds (s := Iio (-1 : ℝ)))).and self_mem_nhdsWithin
  obtain ⟨x, hpos, hlt⟩ := hl.exists
  change 0 < jointCDF _ _ _ _ _ at hpos
  rw [val, ite_eq_right (not_le.mpr hlt)] at hpos
  exact lt_irrefl _ hpos

end FiniteStatePathTest
