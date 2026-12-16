/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.IntegratedIntensityClock
public import Mathlib.Topology.Order.Cadlag
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Moving a physical reaction interval to start at zero -/

@[expose] public section

open MeasureTheory Set
open scoped NNReal

namespace ProbabilityTheory.ReactionTimeChange

open WantedExt.Biology.LocalCommonReactionPathWanted

private lemma coe_add_toNNReal_shift (s : ℝ≥0) {v : ℝ} (hv : 0 ≤ v) :
    ((s : ℝ) + v).toNNReal = s + v.toNNReal := by
  apply NNReal.coe_injective
  rw [NNReal.coe_add, Real.coe_toNNReal _ hv,
    Real.coe_toNNReal _ (add_nonneg (NNReal.coe_nonneg s) hv)]

lemma isRightContinuous_reaction_shift {E : Type*} [TopologicalSpace E] {X : ℝ≥0 → E}
    (h : IsRightContinuous X) (s : ℝ≥0) : IsRightContinuous (fun t ↦ X (s + t)) := by
  intro t
  exact (h (s + t)).comp (continuous_const.add continuous_id).continuousWithinAt (by
    intro u hu
    change t < u at hu
    change s + t < s + u
    exact add_lt_add_right hu s)

/-- **Translation of an integrated nonnegative rate.** For $a:[0,\infty)\to[0,\infty)$
and $s,t\geq 0$, the integral of $v\mapsto a(s+v)$ on $(0,t]$ is equal to the integral of
$a$ on $(s,s+t]$. Both integrals are Lebesgue integrals with value zero when the integrand
is not integrable.

Source: derived here by translating the interval integral. -/
theorem intensityClock_translate (a : ℝ≥0 → ℝ≥0) (s t : ℝ≥0) :
    intensityClock (fun v ↦ a (s + v)) 0 t = intensityClock a s (s + t) := by
  let f (v : ℝ) := (a v.toNNReal : ℝ)
  have hst : (s : ℝ) ≤ ↑(s + t : ℝ≥0) :=
    NNReal.coe_le_coe.mpr (le_add_of_nonneg_right zero_le)
  have h0 : (0 : ℝ) ≤ (t : ℝ) := NNReal.coe_nonneg t
  have h : (∫ v in (0 : ℝ)..(t : ℝ), (a (s + v.toNNReal) : ℝ)) =
      ∫ v in (0 : ℝ)..(t : ℝ), f ((s : ℝ) + v) := by
    apply intervalIntegral.integral_congr_uIoo
    intro v hv
    rw [uIoo_of_le h0] at hv
    simp only [f, coe_add_toNNReal_shift s hv.1.le]
  unfold intensityClock
  simp only [NNReal.coe_zero, ← intervalIntegral.integral_of_le h0,
    ← intervalIntegral.integral_of_le hst, h]
  rw [intervalIntegral.integral_comp_add_left, add_zero, NNReal.coe_add]

/-- **Integrability of a translated nonnegative rate.**
Let $a:[0,\infty)\to[0,\infty)$ and $s,t\geq 0$. If $a$, viewed as a real-valued function,
is Lebesgue integrable on $[s,s+t]$, then $v\mapsto a(s+v)$ is Lebesgue integrable on $[0,t]$.
Both intervals are closed, and $t=0$ is allowed.

Source: derived here by translation of the interval integral. -/
theorem integrableOn_reaction_shift (a : ℝ≥0 → ℝ≥0) (s t : ℝ≥0)
    (h : IntegrableOn (fun v : ℝ ↦ (a v.toNNReal : ℝ)) (Icc (s : ℝ) (↑(s + t) : ℝ))) :
    IntegrableOn (fun v : ℝ ↦ (a (s + v.toNNReal) : ℝ)) (Icc (0 : ℝ) (t : ℝ)) := by
  let f (v : ℝ) := (a v.toNNReal : ℝ)
  have hst : (s : ℝ) ≤ ↑(s + t : ℝ≥0) :=
    NNReal.coe_le_coe.mpr (le_add_of_nonneg_right zero_le)
  have h0 : (0 : ℝ) ≤ (t : ℝ) := NNReal.coe_nonneg t
  have hI : IntervalIntegrable f volume (s : ℝ) (↑(s + t) : ℝ) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mpr (h.mono_set Ioc_subset_Icc_self)
  have he : IntervalIntegrable (fun v : ℝ ↦ f ((s : ℝ) + v)) volume 0 (t : ℝ) := by
    simpa only [sub_self, NNReal.coe_add, add_sub_cancel_left] using hI.comp_add_left (s : ℝ)
  have hf : IntervalIntegrable (fun v : ℝ ↦ (a (s + v.toNNReal) : ℝ)) volume 0 (t : ℝ) := by
    refine he.congr fun v hv ↦ ?_
    rw [uIoc_of_le h0] at hv
    simp only [f, coe_add_toNNReal_shift s hv.1.le]
  rw [integrableOn_Icc_iff_integrableOn_Ioc]
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le h0).mp hf

end ProbabilityTheory.ReactionTimeChange
