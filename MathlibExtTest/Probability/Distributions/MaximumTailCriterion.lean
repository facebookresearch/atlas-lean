/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Distributions.MaximumTailCriterion
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Bounded cutoffs and the zero-intensity case -/

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

private noncomputable abbrev uniformLaw : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

private instance : IsProbabilityMeasure uniformLaw := ⟨by simp [uniformLaw, Real.volume_Icc]⟩

-- The uniform cutoff 1 - 1/n approaches the finite upper endpoint. It does not tend to infinity.
example : Tendsto (fun n : ℕ+ ↦ (Measure.infinitePi (fun _ : ℕ ↦ uniformLaw)).real
      {ω | (⨆ i : Fin (n : ℕ), ω i) ≤ 1 - 1 / (n : ℕ)}) atTop (𝓝 (exp (-1))) := by
  let ν := fun _ : ℕ ↦ uniformLaw
  have hi := iIndepFun_infinitePi (P := ν) (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
  apply (tendsto_measureReal_maximum_iff_tendsto_scaled_tail (ν := uniformLaw) hi
    (fun i ↦ (measurePreserving_eval_infinitePi ν i).hasLaw) (fun n ↦ 1 - 1 / n) 1).mpr
  refine tendsto_const_nhds.congr fun n ↦ ?_
  have hn : (1 : ℝ) ≤ (n : ℕ) := by exact_mod_cast n.pos
  let a := 1 - 1 / ((n : ℕ) : ℝ)
  have ha : 0 ≤ a := sub_nonneg.mpr ((div_le_one (by positivity)).mpr hn)
  have ha' : a ≤ 1 := sub_le_self _ (by positivity)
  have hinter : Iic a ∩ Icc (0 : ℝ) 1 = Icc 0 a := by
    ext x
    simp only [mem_inter_iff, mem_Iic, mem_Icc]; grind
  have hc : cdf uniformLaw a = a := by
    rw [cdf_eq_real, measureReal_def, Measure.restrict_apply measurableSet_Iic, hinter,
      Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal ha]
  change (1 : ℝ) = (n : ℕ) * (1 - cdf uniformLaw a)
  rw [hc, sub_sub_cancel, mul_div_cancel₀ 1 (by positivity)]

-- Necessity still applies when the no-exceedance probabilities tend to one; no continuity
-- or positivity of the individual tail probabilities is required.
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X μ) (hX : ∀ i, HasLaw (X i) ν μ) (t : ℕ → ℝ)
    (h : Tendsto (fun n : ℕ+ ↦ μ.real {ω | (⨆ i : Fin (n : ℕ), X i ω) ≤ t n}) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ+ ↦ (n : ℕ) * (1 - cdf ν (t n))) atTop (𝓝 0) := by
  apply (tendsto_measureReal_maximum_iff_tendsto_scaled_tail hind hX t 0).mp
  simpa using h
