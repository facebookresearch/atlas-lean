/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.ContinuousIroningExistence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Clients of the existence of ironing: the uniform density, and the smooth density
`6 (t - 1/2)² + 1/2` on `[0, 1]`, whose virtual value is not monotone. -/

namespace MathlibExtTest.GameTheory.MechanismDesign.ContinuousIroningExistence

open MathlibExt.GameTheory.MechanismDesign.SingleParameter Set Filter Topology

/-- The uniform density on `[0, 1]` has an ironed virtual value. -/
example : ∃ bar, IsIronedVirtualValue (fun _ ↦ 1) 1 (by simp) bar :=
  exists_isIronedVirtualValue one_pos continuousOn_const (fun _ _ ↦ one_pos) (by simp)

/-- For the uniform density, the revenue curve `q (1 - q)` is concave, so the envelope is the
curve itself. -/
theorem revenueEnvelope_uniform {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    revenueEnvelope (fun _ ↦ 1) 1 q = q * (1 - q) := by
  have hc : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc 0 1) := continuousOn_const
  have hp : ∀ t ∈ Icc (0 : ℝ) 1, (0 : ℝ) < (fun _ ↦ (1 : ℝ)) t := fun _ _ ↦ one_pos
  have hS : ∀ t, tailMass (fun _ ↦ 1) t = 1 - t := fun t ↦ by simp [tailMass]
  refine le_antisymm ?_ ?_
  · refine revenueEnvelope_le_of_concaveOn (D := fun q ↦ q * (1 - q)) one_pos hc hp (by simp)
      ?_ (fun t _ ↦ ?_) hq
    · refine ⟨convex_Icc 0 1, fun x _ y _ a b ha hb hab ↦ ?_⟩
      simp only [smul_eq_mul]
      have hb' : b = 1 - a := by linarith
      subst hb'
      nlinarith [sq_nonneg (x - y), mul_nonneg ha hb]
    · simp only [postedRevenue, hS]
      ring_nf
      exact le_rfl
  · have := postedRevenue_le_revenueEnvelope hc hp (by simp) (t := 1 - q) ⟨by linarith [hq.2],
      by linarith [hq.1]⟩
    simp only [postedRevenue, hS, sub_sub_cancel] at this
    linarith

/-- **The construction on the uniform density.** In the interior of the support the envelope
ironed value is the virtual value `2v - 1`. -/
theorem envelopeIronedValue_uniform {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) :
    envelopeIronedValue (fun _ ↦ 1) 1 v = 2 * v - 1 := by
  have hS : tailMass (fun _ ↦ 1) v = 1 - v := by simp [tailMass]
  rw [envelopeIronedValue_of_mem hv, envelopeSlope, hS]
  have hq : 1 - v ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hv.2], by linarith [hv.1]⟩
  have hd : HasDerivWithinAt (fun q : ℝ ↦ q * (1 - q)) (1 - 2 * (1 - v)) (Iio (1 - v))
      (1 - v) := by
    have := ((hasDerivAt_id' (1 - v)).mul ((hasDerivAt_id' (1 - v)).const_sub 1)).hasDerivWithinAt
      (s := Iio (1 - v))
    convert this using 1
    ring
  have hev : revenueEnvelope (fun _ ↦ 1) 1 =ᶠ[𝓝[Iio (1 - v)] (1 - v)] fun q ↦ q * (1 - q) :=
    Filter.mem_of_superset (Ioo_mem_nhdsLT hq.1) fun q hq' ↦
      revenueEnvelope_uniform ⟨hq'.1.le, hq'.2.le.trans hq.2.le⟩
  rw [(hd.congr_of_eventuallyEq hev (revenueEnvelope_uniform ⟨hq.1.le, hq.2.le⟩)).derivWithin
    (uniqueDiffWithinAt_Iio _)]
  ring

/-- A smooth bimodal density on `[0, 1]`. -/
noncomputable def bimodal (t : ℝ) : ℝ := 6 * (t - 1 / 2) ^ 2 + 1 / 2

/-- The bimodal density is continuous. -/
theorem continuous_bimodal : Continuous bimodal := by
  unfold bimodal
  fun_prop

/-- The bimodal density is positive. -/
theorem bimodal_pos (t : ℝ) : 0 < bimodal t := by
  unfold bimodal
  positivity

/-- A primitive of the bimodal density from `0`, valid for every real `v`; on `[0, 1]` it is the
distribution function. -/
theorem bimodalCDF (v : ℝ) :
    ∫ t in (0 : ℝ)..v, bimodal t = 2 * (v - 1 / 2) ^ 3 + 1 / 4 + v / 2 := by
  unfold bimodal
  rw [intervalIntegral.integral_add (f := fun t : ℝ ↦ 6 * (t - 1 / 2) ^ 2)
      (Continuous.intervalIntegrable (by fun_prop) _ _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right (fun x ↦ x ^ 2), integral_pow,
    intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

/-- The bimodal density has total mass `1` on `[0, 1]`. -/
theorem bimodalTotal : ∫ t in (0 : ℝ)..1, bimodal t = 1 := by
  rw [bimodalCDF]
  norm_num

/-- The virtual value is `-20/43` at `1/8` and `-11/19` at `3/8`. -/
theorem virtualValue_bimodal :
    virtualValue bimodal 0 1 bimodalTotal (1 / 8) = -20 / 43 ∧
      virtualValue bimodal 0 1 bimodalTotal (3 / 8) = -11 / 19 := by
  constructor <;>
  · rw [virtualValue, bimodalCDF]
    norm_num [bimodal]

/-- **The density is not regular.** Its virtual value is not nondecreasing on `[0, 1]`. -/
theorem not_monotoneOn_virtualValue_bimodal :
    ¬ MonotoneOn (virtualValue bimodal 0 1 bimodalTotal) (Icc 0 1) := by
  intro h
  have := h (by norm_num [mem_Icc] : (1 / 8 : ℝ) ∈ Icc 0 1)
    (by norm_num [mem_Icc] : (3 / 8 : ℝ) ∈ Icc 0 1) (by norm_num)
  rw [virtualValue_bimodal.1, virtualValue_bimodal.2] at this
  norm_num at this

/-- So the virtual value itself is not an ironed virtual value of the bimodal density. -/
example : ¬ IsIronedVirtualValue bimodal 1 bimodalTotal
    (virtualValue bimodal 0 1 bimodalTotal) :=
  fun h ↦ not_monotoneOn_virtualValue_bimodal h.monotoneOn

/-- **Existence for an irregular density.** The envelope construction irons the bimodal
density. -/
theorem bimodal_isIronedVirtualValue :
    IsIronedVirtualValue bimodal 1 bimodalTotal (envelopeIronedValue bimodal 1) :=
  isIronedVirtualValue_envelopeIronedValue one_pos continuous_bimodal.continuousOn
    (fun t _ ↦ bimodal_pos t) bimodalTotal

/-- The ironed value differs from the virtual value somewhere on the support. -/
example : ¬ EqOn (envelopeIronedValue bimodal 1) (virtualValue bimodal 0 1 bimodalTotal)
    (Icc 0 1) :=
  fun heq ↦ not_monotoneOn_virtualValue_bimodal
    (bimodal_isIronedVirtualValue.monotoneOn.congr heq)

/-- The revenue envelope vanishes at both ends of the quantile interval. -/
example : revenueEnvelope bimodal 1 0 = 0 ∧ revenueEnvelope bimodal 1 1 = 0 :=
  ⟨revenueEnvelope_zero one_pos continuous_bimodal.continuousOn (fun t _ ↦ bimodal_pos t)
      bimodalTotal,
    revenueEnvelope_one one_pos continuous_bimodal.continuousOn (fun t _ ↦ bimodal_pos t)
      bimodalTotal⟩

end MathlibExtTest.GameTheory.MechanismDesign.ContinuousIroningExistence
