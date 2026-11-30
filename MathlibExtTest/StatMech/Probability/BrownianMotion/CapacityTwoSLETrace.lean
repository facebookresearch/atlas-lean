/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BrownianMotion.CapacityTwoSLETrace
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the capacity-two chordal Loewner trace and Hausdorff gauge

The constant zero path leaves the half-plane intact. Identity maps have the inverse, initial,
and tip properties for that path and zero driver, but at time one their capacity and derivative
are both zero, not the specified nonzero values. The other probes cover time interval endpoints,
removal of the tip, gauge costs, and the Brownian driver at parameter zero.
-/

open scoped ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set
open Complex (I)
open StatMech.SLE
open UpperHalfPlane (upperHalfPlaneSet)

namespace MathlibExtTest.StatMech.Probability.BrownianMotion.CapacityTwoSLETrace

private def realRay (t : ℝ≥0) : ℂ := ((t : ℝ) : ℂ)

example : (1 : ℂ) ∈ traceSegment realRay 1 2 ∧ (2 : ℂ) ∈ traceSegment realRay 1 2 := by
  constructor
  · exact mem_traceSegment.mpr ⟨1, le_rfl, by norm_num, by simp [realRay]⟩
  · exact mem_traceSegment.mpr ⟨2, by norm_num, le_rfl, by norm_num [realRay]⟩

example : traceSegment realRay 2 1 = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨u, h₂, h₁, _⟩ := mem_traceSegment.mp hz
  exact (by norm_num : ¬ (2 : ℝ≥0) ≤ 1) (h₂.trans h₁)

example : traceSegment realRay 1 1 = {1} := by
  ext z
  rw [mem_traceSegment, mem_singleton_iff]
  constructor
  · rintro ⟨u, hu, hu', rfl⟩
    simp [le_antisymm hu' hu, realRay]
  · rintro rfl
    exact ⟨1, le_rfl, le_rfl, by simp [realRay]⟩

private lemma halfPlane_unbounded : ¬ Bornology.IsBounded upperHalfPlaneSet := by
  intro h
  have him : Ioi (0 : ℝ) ⊆ Complex.imCLM '' upperHalfPlaneSet := by
    intro r hr
    refine ⟨(r : ℂ) * I, mem_upperHalfPlane.mpr ?_, by simp [Complex.mul_im]⟩
    simpa [Complex.mul_im] using hr
  exact (not_bddAbove_Ioi (0 : ℝ))
    ((Complex.imCLM.lipschitzWith.isBounded_image h).subset him).bddAbove

private lemma zero_trace_domain (t : ℝ≥0) :
    traceSurvivingDomain (fun _ => 0) t = upperHalfPlaneSet := by
  have hcut : upperHalfPlaneSet \ traceSegment (fun _ => 0) 0 t = upperHalfPlaneSet := by
    ext z
    constructor
    · exact fun hz => hz.1
    · intro hz
      refine ⟨hz, ?_⟩
      rintro hseg
      obtain ⟨_, _, _, hzero⟩ := mem_traceSegment.mp hseg
      simpa [← hzero] using mem_upperHalfPlane.mp hz
  ext z
  rw [mem_traceSurvivingDomain, hcut]
  exact ⟨And.left, fun hz => ⟨hz, by
    rw [isSimplyConnected_upperHalfPlane.isPathConnected.isConnected.isPreconnected.connectedComponentIn hz]
    exact halfPlane_unbounded⟩⟩

-- The past includes the time-one tip, even when it lies in the open half-plane.
example : I ∉ traceSurvivingDomain (fun t => ((t : ℝ) : ℂ) * I) 1 := by
  intro hz
  exact (mem_traceSurvivingDomain.mp hz).1.2
    (mem_traceSegment.mpr ⟨1, by simp, le_rfl, by simp⟩)

-- A full circle about 2i cuts off a bounded pocket. Its center is in the half-plane off the
-- trace, but a component containing the center cannot cross the missing circle.
example :
    let c : ℂ := 2 * I
    let γ (u : ℝ≥0) := circleMap c 1 ((u : ℝ) - Real.pi)
    let T : ℝ≥0 := ⟨2 * Real.pi, by positivity⟩
    c ∈ upperHalfPlaneSet \ traceSegment γ 0 T ∧ c ∉ traceSurvivingDomain γ T := by
  intro c γ T
  have hcircle : traceSegment γ 0 T = Metric.sphere c 1 := by
    apply Subset.antisymm
    · intro z hz
      obtain ⟨u, _, _, rfl⟩ := mem_traceSegment.mp hz
      exact circleMap_mem_sphere c (by norm_num) _
    · intro z hz
      have hnorm : ‖z - c‖ = 1 := by simpa [Complex.dist_eq] using Metric.mem_sphere.mp hz
      have hlo := Complex.neg_pi_lt_arg (z - c)
      have hhi := Complex.arg_le_pi (z - c)
      let u : ℝ≥0 := ⟨(z - c).arg + Real.pi, by linarith⟩
      refine mem_traceSegment.mpr ⟨u, bot_le, ?_, ?_⟩
      · change (z - c).arg + Real.pi ≤ 2 * Real.pi
        linarith
      · change circleMap c 1 ((z - c).arg + Real.pi - Real.pi) = z
        rw [add_sub_cancel_right]
        apply sub_left_injective (b := c)
        change circleMap c 1 (z - c).arg - c = z - c
        rw [circleMap_sub_center, ← hnorm, circleMap_zero_norm_arg]
  let D := upperHalfPlaneSet \ traceSegment γ 0 T
  have hc : c ∈ D := by
    change c ∈ upperHalfPlaneSet \ traceSegment γ 0 T
    rw [hcircle]
    exact ⟨mem_upperHalfPlane.mpr (by norm_num [c, Complex.mul_im]), by simp⟩
  refine ⟨hc, fun hsurvives => (mem_traceSurvivingDomain.mp hsurvives).2 ?_⟩
  let C := connectedComponentIn D c
  refine Metric.isBounded_closedBall.subset (show C ⊆ Metric.closedBall c 1 from ?_)
  intro z hz
  by_cases hz' : dist z c ≤ 1
  · exact Metric.mem_closedBall.mpr hz'
  · have hrad : IsPreconnected ((fun w : ℂ => dist w c) '' C) :=
      isPreconnected_connectedComponentIn.image _ (continuous_id.dist continuous_const).continuousOn
    have h0 : (0 : ℝ) ∈ (fun w : ℂ => dist w c) '' C :=
      ⟨c, mem_connectedComponentIn hc, dist_self c⟩
    have hzrad := mem_image_of_mem (fun w : ℂ => dist w c) hz
    obtain ⟨w, hw, hw₁⟩ := hrad.ordConnected.out h0 hzrad
      (show (1 : ℝ) ∈ Icc 0 (dist z c) from ⟨by norm_num, (lt_of_not_ge hz').le⟩)
    have hwD : w ∈ D := connectedComponentIn_subset D c hw
    exact (hwD.2 (hcircle.symm ▸ Metric.mem_sphere.mpr hw₁)).elim

example : Continuous (fun _ : ℝ≥0 => (0 : ℂ)) ∧
    (∀ _ : ℝ≥0, (0 : ℂ) ∈ closedUpperHalfPlane) :=
  ⟨continuous_const, fun _ => mem_closedUpperHalfPlane.mpr (by simp)⟩

example (t : ℝ≥0) :
    DifferentiableOn ℂ id (traceSurvivingDomain (fun _ => 0) t) ∧
    DifferentiableOn ℂ id upperHalfPlaneSet ∧
    MapsTo id (traceSurvivingDomain (fun _ => 0) t) upperHalfPlaneSet ∧
    MapsTo id upperHalfPlaneSet (traceSurvivingDomain (fun _ => 0) t) ∧
    LeftInvOn id id (traceSurvivingDomain (fun _ => 0) t) ∧ RightInvOn id id upperHalfPlaneSet ∧
    EqOn id id upperHalfPlaneSet := by
  rw [zero_trace_domain]
  exact ⟨differentiable_id.differentiableOn, differentiable_id.differentiableOn,
    mapsTo_id _, mapsTo_id _, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

example : Tendsto (fun y : ℝ => id ((0 : ℂ) + (y : ℂ) * I)) (𝓝[>] 0) (𝓝 (0 : ℂ)) := by
  have h := (Complex.continuous_ofReal.tendsto (0 : ℝ)).mul_const I
  simpa using h.mono_left nhdsWithin_le_nhds

-- Capacity at time one is two, whereas for identity maps the normalization expression is zero.
example : ¬ IsCapacityTwoWitness (fun _ => 0) (fun _ => 0) (fun _ => id) (fun _ => id) := by
  intro h
  have hcap : Tendsto (fun z : ℂ => z * (id z - z))
      (cocompact ℂ ⊓ 𝓟 (traceSurvivingDomain (fun _ => 0) 1)) (𝓝 (2 : ℂ)) := by
    simpa only [NNReal.coe_one, Complex.ofReal_one, mul_one] using h.capacity 1
  rw [zero_trace_domain] at hcap
  have : NeBot (cocompact ℂ ⊓ 𝓟 upperHalfPlaneSet) := by
    rw [neBot_iff, Ne, inf_principal_eq_bot, ← Metric.cobounded_eq_cocompact]
    exact halfPlane_unbounded
  simp at hcap

-- Independently, the time derivative at the surviving point i is zero, not 2/i.
example : ¬ IsCapacityTwoWitness (fun _ => 0) (fun _ => 0) (fun _ => id) (fun _ => id) := by
  intro h
  have hi : I ∈ traceSurvivingDomain (fun _ => 0) 1 := by
    rw [zero_trace_domain]
    exact mem_upperHalfPlane.mpr (by simp)
  have hode : HasDerivWithinAt (fun _ : ℝ => I) (2 / I) (Ici 0) 1 := by
    simpa [loewnerField_apply] using h.hasDerivWithinAt 1 I hi
  have hu := uniqueDiffOn_Ici 0 (1 : ℝ) (by simp)
  have heq : derivWithin (fun _ : ℝ => I) (Ici 0) 1 = 2 / I := hode.derivWithin hu
  rw [derivWithin_fun_const] at heq
  exact (div_ne_zero two_ne_zero Complex.I_ne_zero) heq.symm

-- A client recovers the origin and the vertical tip for an arbitrary capacity-two trace.
example {U : ℝ≥0 → ℝ} {γ : ℝ≥0 → ℂ} (h : IsCapacityTwoTrace U γ) (t : ℝ≥0) :
    γ 0 = 0 ∧ ∃ f : ℂ → ℂ,
      Tendsto (fun y : ℝ => f ((U t : ℂ) + (y : ℂ) * I)) (𝓝[>] 0) (𝓝 (γ t)) := by
  obtain ⟨_, f, hmaps⟩ := isCapacityTwoTrace_iff.mp h
  exact ⟨hmaps.trace_zero, f t, hmaps.tip t⟩

-- Time-one evaluation must be measurable, not merely almost-everywhere measurable. The
-- driving process must have almost-surely continuous paths even though scaling by zero
-- makes its values immaterial to the deterministic trace condition.
example {Ω : Type*} [MeasurableSpace Ω] {γ : Ω → ℝ≥0 → ℂ} {P : Measure Ω}
    (h : IsOrdinaryChordalSLE 0 γ P) :
    Measurable (fun ω => γ ω 1) ∧
      ∃ B : ℝ≥0 → Ω → ℝ, (∀ᵐ ω ∂P, Continuous (fun t => B t ω)) ∧
        ∀ᵐ ω ∂P, IsCapacityTwoTrace (fun _ => 0) (γ ω) := by
  obtain ⟨B, hB, htrace⟩ := h.brownian_driver
  refine ⟨h.measurable_eval 1, B, hB.cont, ?_⟩
  have hdriver (ω : Ω) : (fun t => Real.sqrt 0 * B t ω) = fun _ => 0 := by
    funext t
    simp
  simpa only [hdriver] using htrace

example : IsSLEGauge (id : ℝ → ℝ) :=
  IsSLEGauge.mk continuous_id.continuousOn (monotone_id.monotoneOn _) rfl (fun _ hr => hr)

example : ¬ IsSLEGauge (fun _ => 0) := by
  intro h
  exact (lt_irrefl 0) (h.positive 1 zero_lt_one)

-- Every positive scale admits a countable fine cover with zero total cost for the zero function.
example : sleHausdorffGauge (fun _ => 0) = 0 := by
  apply le_antisymm _ bot_le
  intro s
  change sleHausdorffGauge (fun _ => 0) s ≤ 0
  rw [sleHausdorffGauge_apply]
  refine iSup₂_le fun r hr => ?_
  obtain ⟨a, ha⟩ := TopologicalSpace.exists_dense_seq ℂ
  let v (n : ℕ) := Metric.eball (a n) (r / 2)
  have hcover : s ⊆ ⋃ n, v n := by
    intro z _
    obtain ⟨w, hw, ⟨n, rfl⟩⟩ := EMetric.dense_iff.mp ha z (r / 2)
      (ENNReal.div_pos hr.ne' ENNReal.ofNat_ne_top)
    exact mem_iUnion.mpr ⟨n, by simpa [v, Metric.mem_eball, edist_comm] using hw⟩
  have hdiam : ∀ n, Metric.ediam (v n) ≤ r := fun n =>
    Metric.ediam_eball_le.trans <| by
      rw [mul_comm, ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
  refine iInf_le_of_le v (iInf_le_of_le hcover (iInf_le_of_le hdiam ?_))
  simp

-- A cover of a singleton needs at least one nonempty set; a single singleton is enough at
-- every scale. With a constant real cost of three this gives exactly three, not zero.
example : sleHausdorffGauge (fun _ => 3) ({0} : Set ℂ) = 3 := by
  classical
  rw [sleHausdorffGauge_apply]
  simp only [ENNReal.ofReal_ofNat]
  apply le_antisymm
  · refine iSup₂_le fun r _ => ?_
    let v (n : ℕ) : Set ℂ := if n = 0 then {0} else ∅
    refine iInf_le_of_le v (iInf_le_of_le ?_ (iInf_le_of_le ?_ ?_))
    · exact fun z hz => mem_iUnion.mpr ⟨0, by simpa [v] using hz⟩
    · intro n
      by_cases hn : n = 0 <;> simp [v, hn]
    · rw [tsum_eq_single 0]
      · simp [v]
      · intro n hn
        simp [v, hn]
  · refine le_iSup₂_of_le 1 zero_lt_one (le_iInf fun v => le_iInf fun hv => le_iInf fun _ => ?_)
    obtain ⟨n, hn⟩ := mem_iUnion.mp (hv (mem_singleton 0))
    exact le_trans (le_iSup (fun _ : (v n).Nonempty => (3 : ℝ≥0∞)) ⟨0, hn⟩)
      (le_tsum (fun j => ⨆ _ : (v j).Nonempty, (3 : ℝ≥0∞)) n)

-- On a real interval embedded in ℂ, the linear radius cost gives its ordinary length.
example : sleHausdorffGauge id (traceSegment realRay 1 3) = 2 := by
  let S := traceSegment realRay 1 3
  have hS : S = Complex.ofReal '' Icc (1 : ℝ) 3 := by
    ext z
    rw [show z ∈ S ↔ z ∈ traceSegment realRay 1 3 from Iff.rfl, mem_traceSegment, mem_image]
    constructor
    · rintro ⟨u, hu₁, hu₃, rfl⟩
      exact ⟨u, ⟨by exact_mod_cast hu₁, by exact_mod_cast hu₃⟩, rfl⟩
    · rintro ⟨u, ⟨hu₁, hu₃⟩, rfl⟩
      have hu : 0 ≤ u := (by norm_num : (0 : ℝ) ≤ 1).trans hu₁
      exact ⟨⟨u, hu⟩, by exact_mod_cast hu₁, by exact_mod_cast hu₃, rfl⟩
  have hlength : μH[1] S = 2 := by
    rw [hS, Complex.isometry_ofReal.hausdorffMeasure_image (Or.inl (by norm_num)),
      hausdorffMeasure_real, Real.volume_Icc]
    norm_num
  rw [← hlength, sleHausdorffGauge_apply, Measure.hausdorffMeasure_apply]
  simp only [id_eq, ENNReal.rpow_one]
  apply le_antisymm
  · refine iSup₂_mono fun r hr => iInf_mono fun v => iInf_mono fun hv => iInf_mono fun hv' => ?_
    refine tsum_le_tsum fun n => iSup_mono fun _ => ?_
    by_cases hfin : Metric.ediam (v n) = ⊤
    · exact hfin ▸ le_top
    · exact (ENNReal.ofReal_toReal hfin).le
  · refine iSup₂_le fun r hr => ?_
    have hr' : 0 < min r 1 := lt_min hr zero_lt_one
    refine le_trans (iInf_mono fun v => iInf_mono fun hv => le_iInf fun hd => ?_)
      (le_iSup₂_of_le (min r 1) hr' le_rfl)
    refine iInf_le_of_le (fun n => (hd n).trans (min_le_left ..)) ?_
    have hfin n : Metric.ediam (v n) ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp) ((hd n).trans (min_le_right ..))
    simp [ENNReal.ofReal_toReal (hfin _)]

end MathlibExtTest.StatMech.Probability.BrownianMotion.CapacityTwoSLETrace
