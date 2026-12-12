/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import MathlibExt.MeasureTheory.Function.LpNormTendstoEssSup

/-!
# High-exponent norms of essentially unbounded functions

The superlevel-set lower bound needs no finite total mass. Even if the superlevel set itself
has infinite measure, replacing its mass in the bound by the smaller of its mass and one gives
a positive finite comparison. On finite measure spaces this supplies the unbounded case of the
limit of the extended norms; the bounded case uses the existing real-valued limit theorem.
-/

public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

namespace MeasureTheory

private lemma tendsto_small_mass_root {m : ℝ≥0} (hm : m ≠ 0) :
    Tendsto (fun p : ℝ≥0 ↦ (m : ℝ≥0∞) ^ (p : ℝ)⁻¹) atTop (𝓝 1) := by
  have hzero : Tendsto (fun p : ℝ≥0 ↦ (p : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)
  have h := (tendsto_const_nhds (x := m)).nnrpow hzero (Or.inl hm)
  simpa only [NNReal.rpow_zero, Function.comp_def, ENNReal.coe_one,
    ENNReal.coe_rpow_of_ne_zero hm] using (ENNReal.continuous_coe.tendsto _).comp h

/-- **An infinite essential supremum forces high-exponent norms to diverge.**
Let $f$ be almost everywhere strongly measurable with values in a normed abelian group. If the
essential supremum of $\|f\|$ is infinite, then its extended $L^p$ norms eventually exceed
any prescribed finite bound as the finite exponent tends to infinity. The measure need not be
finite or σ-finite.

Source: derived here. The unit-interval limit is posed as an exercise in Richard F. Bass,
*Real Analysis for Graduate Students*, version 5.0, §15.5, Exercise 15.4, p. 155,
https://bass.math.uconn.edu/. The hint on p. 441 uses a positive-measure superlevel set;
the argument allowing infinite superlevel mass is derived here. -/
theorem tendsto_eLpNorm_top_of_infinite_essSup {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] {μ : Measure X} {f : X → E} (hf : AEStronglyMeasurable f μ)
    (hInf : eLpNorm f ∞ μ = ∞) : Tendsto (fun p : ℝ≥0 ↦ eLpNorm f p μ) atTop (𝓝 ∞) := by
  rw [eLpNorm_exponent_top hf, eLpNormEssSup_eq_essSup_eNorm] at hInf
  refine ENNReal.tendsto_nhds_top_iff_nnreal.mpr fun R ↦ ?_
  let B : ℝ≥0 := R + 1
  let S := {x | (B : ℝ≥0∞) ≤ ‖f x‖ₑ}
  have hS : μ S ≠ 0 := by
    intro hz
    have hl := (measure_eq_zero_iff_ae_notMem.mp hz).mono fun x hx ↦
      le_of_lt (lt_of_not_ge (show ¬(B : ℝ≥0∞) ≤ ‖f x‖ₑ from hx))
    have h := essSup_le_of_ae_le (B : ℝ≥0∞) hl
    rw [hInf] at h
    exact ENNReal.coe_ne_top (top_unique h)
  let a := min (μ S) 1
  have ha : 0 < a := lt_min (pos_iff_ne_zero.mpr hS) zero_lt_one
  have hfin : a ≠ ∞ := ((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne
  lift a to ℝ≥0 using hfin with m hm
  have hlim : Tendsto (fun p : ℝ≥0 ↦ (B : ℝ≥0∞) * (m : ℝ≥0∞) ^ (p : ℝ)⁻¹) atTop (𝓝 B) := by
    simpa only [mul_one] using ENNReal.Tendsto.const_mul (a := (B : ℝ≥0∞))
      (tendsto_small_mass_root (ENNReal.coe_pos.mp ha).ne') (Or.inl one_ne_zero)
  have hRB : (R : ℝ≥0∞) < B := ENNReal.coe_lt_coe.mpr (lt_add_of_pos_right _ zero_lt_one)
  filter_upwards [hlim.eventually_const_lt hRB, eventually_gt_atTop (0 : ℝ≥0)] with p hR hp
  have hmono : (m : ℝ≥0∞) ≤ μ S := hm.trans_le (min_le_left _ _)
  have h := le_eLpNorm_of_bddBelow' (μ := μ) (p := (p : ℝ≥0∞)) (ENNReal.coe_pos.mpr hp).ne'
    ENNReal.coe_ne_top (f := f) (B : ℝ≥0∞) (s := S) (Eventually.of_forall fun _ hx ↦ hx)
  apply hR.trans_le
  calc (B : ℝ≥0∞) * (m : ℝ≥0∞) ^ (p : ℝ)⁻¹ ≤ B * (μ S) ^ (p : ℝ)⁻¹ := by gcongr
       _ ≤ eLpNorm f p μ := by simpa only [one_div, ENNReal.coe_toReal] using h

/-- **On finite measure spaces high-exponent norms converge even for unbounded functions.**
Let $\mu$ be finite and let $f$ be almost everywhere strongly measurable with values in a normed
additive group. Its extended $L^p$ norms tend to its extended $L^\infty$ norm as the finite
exponent tends to infinity. In particular the norms tend to infinity if $f$ is not essentially
bounded; no finite moment is required.

Source: derived here in this generality. The result on the Borel unit interval with Lebesgue
measure is posed as an exercise in Richard F. Bass, *Real Analysis for Graduate Students*,
version 5.0, §15.5, Exercise 15.4, p. 155, https://bass.math.uconn.edu/. The hint on p. 441
uses a superlevel-set lower bound and an essential-supremum upper bound. -/
theorem tendsto_eLpNorm_highExponent_finiteMeasure {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] {μ : Measure X} [IsFiniteMeasure μ] {f : X → E}
    (hf : AEStronglyMeasurable f μ) :
    Tendsto (fun p : ℝ≥0 ↦ eLpNorm f p μ) atTop (𝓝 (eLpNorm f ∞ μ)) := by
  by_cases H : eLpNorm f ∞ μ = ∞
  · rw [H]
    exact tendsto_eLpNorm_top_of_infinite_essSup hf H
  · have hb : MemLp (fun x ↦ ‖f x‖) ∞ μ := by
      rwa [memLp_iff, eLpNorm_norm f hf, lt_top_iff_ne_top]
    open MathlibExt.Analysis.FunctionalAnalysis.LpNormTendstoEssSupWanted in
      simpa only [eLpNorm_norm f hf] using
        tendsto_eLpNorm_atTop_eLpNorm_top_of_isFiniteMeasure (measure_lt_top μ univ) hb

end MeasureTheory
