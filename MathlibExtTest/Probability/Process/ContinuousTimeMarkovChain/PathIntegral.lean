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

-- The sharp coordinate bounds include both endpoints: a clock at zero spends the whole
-- interval at −1, and a clock beyond the interval spends it at +1.
private theorem signed_bounds (a : ℝ) :
    let L := fun b ↦ occupationIntegral jump speed 2 b (0 : Fin 1)
    (-2 ≤ L a ∧ L a ≤ 2) ∧ L 0 = -2 ∧ L 3 = 2 := by
  intro L
  have bounds := occupationIntegral_bounds measurable_jump speed
    (m := fun _ ↦ -1) (M := fun _ ↦ 1)
    (fun i j ↦ by unfold speed; split <;> norm_num)
    (fun i j ↦ by unfold speed; split <;> norm_num)
    (t := 2) (by norm_num) a (0 : Fin 1)
  refine ⟨by simpa [L] using bounds, ?_, ?_⟩
  · change occupationIntegral jump speed 2 0 0 = -2
    rw [after_jump (by norm_num) (by norm_num)]
    norm_num
  · exact before_jump (by norm_num) (by norm_num) 0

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
private theorem absorbing_chain (i : Fin 2) : IsRegularMarkovJumpProcess (Measure.dirac ())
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
    IsRegularMarkovJumpProcess (Measure.dirac ()) X (fun _ ↦ 0) ∧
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

private def rate : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i k ↦ if i = 0 then (if k = 0 then -1 else 1) else 0

private noncomputable def transition (s t : ℝ≥0) (i k : Fin 2) : ℝ :=
  if i = 0 then (if k = 0 then Real.exp (s - (t : ℝ)) else 1 - Real.exp (s - (t : ℝ)))
    else if k = 0 then 0 else 1

-- All clocks still running at s give the very same history through s. In particular an
-- arbitrary event of the natural filtration either contains the whole tail or none of it.
private theorem past_tail {s : ℝ≥0} {A : Set ℝ}
    (hA : MeasurableSet[(Filtration.natural jump (fun u ↦
      (measurable_jump.comp (measurable_const.prodMk measurable_id) :
        Measurable (jump u)).stronglyMeasurable)) s] A) {a b : ℝ}
    (ha : (s : ℝ) < a) (hb : (s : ℝ) < b) : a ∈ A ↔ b ∈ A := by
  have hmeas (u : ℝ≥0) : StronglyMeasurable (jump u) :=
    (measurable_jump.comp (measurable_const.prodMk measurable_id) :
      Measurable (jump u)).stronglyMeasurable
  change MeasurableSet[(Filtration.natural jump hmeas) s] A at hA
  rw [Filtration.natural_eq_comap jump hmeas s] at hA
  obtain ⟨B, _, rfl⟩ := hA
  have he : (fun j : Iic s ↦ jump j.val a) = fun j : Iic s ↦ jump j.val b := by
    funext j
    have h : (j.val : ℝ) ≤ s := j.property
    simp [jump, not_le.mpr (h.trans_lt ha), not_le.mpr (h.trans_lt hb)]
  exact (congrArg (· ∈ B) he).to_iff

private theorem tail_mass {t : ℝ} (ht : 0 ≤ t) :
    (expMeasure 1).real (Ioi t) = Real.exp (-t) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  rw [← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ, ← cdf_eq_real]
  simp [cdf_expMeasure_eq one_pos, ht]

private theorem at_zero_iff (u : ℝ≥0) (a : ℝ) : jump u a = 0 ↔ (u : ℝ) < a := by
  simp [jump]

private theorem at_one_iff (u : ℝ≥0) (a : ℝ) : jump u a = 1 ↔ a ≤ (u : ℝ) := by
  simp [jump]

private theorem two_cases (i : Fin 2) : i = 0 ∨ i = 1 := by omega

private theorem markov_law (s t : ℝ≥0) (hst : s ≤ t) (i k : Fin 2) (A : Set ℝ)
    (hA : MeasurableSet[(Filtration.natural jump (fun u ↦
      (measurable_jump.comp (measurable_const.prodMk measurable_id) :
        Measurable (jump u)).stronglyMeasurable)) s] A) :
    (expMeasure 1).real {a | a ∈ A ∧ jump s a = i ∧ jump t a = k} =
      (expMeasure 1).real {a | a ∈ A ∧ jump s a = i} * transition s t i k := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hst' : (s : ℝ) ≤ t := hst
  have ex : Real.exp (-(s : ℝ)) * Real.exp (s - (t : ℝ)) = Real.exp (-t : ℝ) := by
    rw [← Real.exp_add]; congr 1; ring
  rcases two_cases i with rfl | rfl
  · by_cases h : ∃ a ∈ A, (s : ℝ) < a
    · obtain ⟨a, ha, hs⟩ := h
      have allTail {b : ℝ} (hb : (s : ℝ) < b) : b ∈ A := (past_tail hA hs hb).mp ha
      have e : {b | b ∈ A ∧ jump s b = 0} = Ioi (s : ℝ) := by
        ext b; simp only [mem_ofPred_eq, at_zero_iff, mem_Ioi]; tauto
      simp only [e, tail_mass (t := (s : ℝ)) s.property]
      rcases two_cases k with rfl | rfl
      · have f : {b | b ∈ A ∧ jump s b = 0 ∧ jump t b = 0} = Ioi (t : ℝ) := by
          ext b; simp only [mem_ofPred_eq, at_zero_iff, mem_Ioi]
          exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨allTail (hst'.trans_lt h), hst'.trans_lt h, h⟩⟩
        simpa [f, tail_mass (t := (t : ℝ)) t.property, transition] using ex.symm
      · have f : {b | b ∈ A ∧ jump s b = 0 ∧ jump t b = 1} = Ioi (s : ℝ) \ Ioi (t : ℝ) := by
          ext b
          simp only [mem_ofPred_eq, at_zero_iff, at_one_iff, Set.mem_sdiff, mem_Ioi, not_lt]
          exact ⟨And.right, fun h ↦ ⟨allTail h.1, h⟩⟩
        rw [f, measureReal_sdiff (Ioi_subset_Ioi hst') measurableSet_Ioi]
        simp [tail_mass (t := (s : ℝ)) s.property, tail_mass (t := (t : ℝ)) t.property,
          transition, mul_sub, ex]
    · have none (a : ℝ) (ha : a ∈ A) : jump s a ≠ 0 := fun hz ↦ h ⟨a, ha, (at_zero_iff s a).mp hz⟩
      have e : {a | a ∈ A ∧ jump s a = 0} = ∅ := eq_empty_iff_forall_notMem.mpr
        (fun a ⟨ha,hz⟩ ↦ none a ha hz)
      have f : {a | a ∈ A ∧ jump s a = 0 ∧ jump t a = k} = ∅ := eq_empty_iff_forall_notMem.mpr
        (fun a ⟨ha,hz,_⟩ ↦ none a ha hz)
      simp [e, f]
  · have stay {a : ℝ} (hs : jump s a = 1) : jump t a = 1 :=
      (at_one_iff t a).mpr (((at_one_iff s a).mp hs).trans hst')
    rcases two_cases k with rfl | rfl
    · have f : {a | a ∈ A ∧ jump s a = 1 ∧ jump t a = 0} = ∅ :=
        eq_empty_iff_forall_notMem.mpr (fun a ⟨_,hs,ht⟩ ↦
          (show (1 : Fin 2) ≠ 0 by decide) ((stay hs).symm.trans ht))
      simp [f, transition]
    · have f : {a | a ∈ A ∧ jump s a = 1 ∧ jump t a = 1} = {a | a ∈ A ∧ jump s a = 1} := by
        ext; exact ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, stay h.2⟩⟩
      simp [f, transition]

private theorem jump_cadlag (a : ℝ) : IsCadlag (fun s ↦ jump s a) := by
  constructor
  · intro s
    change Tendsto (fun u ↦ jump u a) (𝓝[>] s) (𝓝 (jump s a))
    apply tendsto_const_nhds.congr'
    by_cases ha : a ≤ (s : ℝ)
    · filter_upwards [self_mem_nhdsWithin (s := Ioi s)] with u hu
      have hu' : (s : ℝ) < u := hu
      simp [jump, ha, ha.trans hu'.le]
    · have he := (NNReal.continuous_coe.tendsto s).eventually (Iio_mem_nhds (lt_of_not_ge ha))
      filter_upwards [he.filter_mono nhdsWithin_le_nhds] with u hu
      simp [jump, ha, not_le.mpr (show (u : ℝ) < a from hu)]
  · intro s
    by_cases ha : a < (s : ℝ)
    · refine ⟨1, tendsto_const_nhds.congr' ?_⟩
      have he := (NNReal.continuous_coe.tendsto s).eventually (Ioi_mem_nhds ha)
      filter_upwards [he.filter_mono nhdsWithin_le_nhds] with u hu
      simp [jump, (show a < (u : ℝ) from hu).le]
    · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin (s := Iio s)] with u hu
      have hu' : (u : ℝ) < s := hu
      simp [jump, not_le.mpr (hu'.trans_le (le_of_not_gt ha))]

private theorem integrated_hazard (s t : ℝ) :
    (∫ r in s..t, Real.exp (s - r)) = 1 - Real.exp (s - t) := by
  simp

-- The unit-rate exponential law is a probability measure by positivity of the rate.
local instance unitRateProbability : IsProbabilityMeasure (expMeasure 1) :=
  isProbabilityMeasure_expMeasure one_pos

private theorem exponential_jump_chain :
    IsRegularMarkovJumpProcess (expMeasure 1) jump (fun _ ↦ rate) := by
  refine ⟨measurable_jump, ae_of_all _ jump_cadlag, ?_, fun _ _ ↦ continuous_const,
    ⟨1, ?_⟩, ?_, ⟨transition, ?_, markov_law, ?_, ?_⟩⟩
  · intro t
    constructor
    · intro i k hik
      rcases two_cases i with rfl | rfl <;> rcases two_cases k with rfl | rfl <;> simp_all [rate]
    · intro i
      rcases two_cases i with rfl | rfl <;> norm_num [rate, Fin.sum_univ_two]
  · intro t i k
    rcases two_cases i with rfl | rfl <;> rcases two_cases k with rfl | rfl <;> norm_num [rate]
  · intro i
    rcases two_cases i with rfl | rfl
    · right
      norm_num [rate, Real.volume_Ici]
    · left; simp [rate]
  · intro s t hst i
    have he : Real.exp (s - (t : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (sub_nonpos.mpr hst)
    rcases two_cases i with rfl | rfl
    · refine ⟨fun k ↦ ?_, by simp [transition, Fin.sum_univ_two]⟩
      rcases two_cases k with rfl | rfl <;> simp [transition, he, Real.exp_nonneg]
    · exact ⟨fun k ↦ by rcases two_cases k with rfl | rfl <;> simp [transition],
        by simp [transition, Fin.sum_univ_two]⟩
  · intro t i k
    rcases two_cases i with rfl | rfl <;> rcases two_cases k with rfl | rfl <;>
      simp only [transition, ite_true, Fin.isValue, one_ne_zero, ite_false] <;> fun_prop
  · intro s t hst i k
    rcases two_cases i with rfl | rfl <;> rcases two_cases k with rfl | rfl <;>
      simp [transition, rate, Fin.sum_univ_two, Finset.sum_erase_eq_sub, sub_eq_add_neg, add_comm]
    simpa [sub_eq_add_neg, add_comm] using (integrated_hazard (s : ℝ) (t : ℝ)).symm

-- This witness and this derivative use the same chain, its actual joint law and the very
-- same incoming row product as the transport equation. The spatial derivative vanishes
-- above the upper front, so the full transport residual there is just the time derivative.
private theorem one_way_transport :
    IsRegularMarkovJumpProcess (expMeasure 1) jump (fun _ ↦ rate) ∧
    HasDerivAt (fun t ↦ jointCDF (expMeasure 1) jump speed (t, fun _ ↦ 2) 1)
      (jointRateFlow (expMeasure 1) jump speed (fun _ ↦ rate) (1, fun _ ↦ 2) 1) 1 ∧
    HasDerivAt (fun x : ℝ ↦ jointCDF (expMeasure 1) jump speed (1, fun _ ↦ x) 1) 0 2 ∧
    0 < jointRateFlow (expMeasure 1) jump speed (fun _ ↦ rate) (1, fun _ ↦ 2) 1 := by
  refine ⟨exponential_jump_chain, ?_, ?_, ?_⟩
  · simpa [jointRateFlow, Matrix.vecMul, dotProduct, Fin.sum_univ_two, rate] using incoming_flow
  · apply (hasDerivAt_const (2 : ℝ) (1 - Real.exp (-1))).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds (show (1 : ℝ) < 2 by norm_num)] with x hx using
      (exteriorCDF (t := 1) (x := x) (by norm_num) hx.le).1
  · simpa [jointRateFlow, Matrix.vecMul, dotProduct, Fin.sum_univ_two, rate,
      (exteriorCDF (t := 1) (x := 2) (by norm_num) (by norm_num)).2] using Real.exp_pos (-1)

-- An infinite multiple of the unit point mass collapses all events under `Measure.real`.
-- In particular a certain switch and an impossible return cannot be told apart that way.
private noncomputable def infiniteLaw : Measure Unit := (⊤ : ENNReal) • Measure.dirac ()

private noncomputable def switchAtOne (t : ℝ≥0) (_ : Unit) : Fin 2 := jump t 1

open scoped Classical in
private theorem infiniteLaw_mass (A : Set Unit) :
    infiniteLaw A = (if () ∈ A then (⊤ : ENNReal) else 0) := by
  by_cases h : () ∈ A <;> simp [infiniteLaw, Measure.dirac_apply', h]

private theorem infiniteLaw_real (A : Set Unit) : infiniteLaw.real A = 0 := by
  rw [measureReal_def, infiniteLaw_mass]
  split <;> simp

private theorem reject_infinite_switch :
    let crossing := {ω | switchAtOne 0 ω = 0 ∧ switchAtOne 2 ω = 1}
    let reversal := {ω | switchAtOne 0 ω = 1 ∧ switchAtOne 2 ω = 0}
    infiniteLaw crossing = ⊤ ∧ infiniteLaw reversal = 0 ∧
      infiniteLaw.real crossing = infiniteLaw.real reversal ∧
      ¬IsProbabilityMeasure infiniteLaw := by
  -- Removing the probability premise makes this very process type elaborate: the test must fail.
  fail_if_success let _ : Prop := IsRegularMarkovJumpProcess infiniteLaw switchAtOne (fun _ ↦ 0)
  norm_num [infiniteLaw_mass, infiniteLaw_real, isProbabilityMeasure_iff, switchAtOne, jump]

end FiniteStatePathTest
