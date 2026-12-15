/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

/-! # Integrated intensity clocks for time-changed counting paths -/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal

-- Preserve the full name used by the local reaction-path statements.
namespace WantedExt.Biology.LocalCommonReactionPathWanted

/-- Integrated nonnegative intensity between two physical times $s$ and $t$, the integral of
the intensity over $(s, t]$. The value is $0$ when $t \le s$, and also when the intensity is not
integrable on $(s, t]$. -/
noncomputable def intensityClock (a : ℝ≥0 → ℝ≥0) (s t : ℝ≥0) : ℝ≥0 :=
  (∫ v in Ioc (s : ℝ) (t : ℝ), (a v.toNNReal : ℝ)).toNNReal

/-- **Continuity of an integrated clock.** For an integrable nonnegative rate on a closed time
interval, the integrated intensity from the left endpoint varies continuously with the right
endpoint within that interval.

Source: derived here from continuity of the integral with a moving upper limit. -/
theorem continuousOn_intensityClock {a : ℝ≥0 → ℝ≥0} {s T : ℝ≥0} (hs : s ≤ T)
    (h : IntegrableOn (fun v : ℝ ↦ (a v.toNNReal : ℝ)) (Icc (s : ℝ) (T : ℝ))) :
    ContinuousOn (intensityClock a s) (Icc s T) := by
  have hst : (s : ℝ) ≤ T := NNReal.coe_le_coe.mpr hs
  have hi : IntegrableOn (fun v : ℝ ↦ (a v.toNNReal : ℝ)) (uIcc (s : ℝ) (T : ℝ)) := by
    rwa [uIcc_of_le hst]
  have hc := intervalIntegral.continuousOn_primitive_interval hi
  rw [uIcc_of_le hst] at hc
  have hmap : MapsTo ((↑) : ℝ≥0 → ℝ) (Icc s T) (Icc (s : ℝ) (T : ℝ)) :=
    fun _ ht ↦ ⟨NNReal.coe_le_coe.mpr ht.1, NNReal.coe_le_coe.mpr ht.2⟩
  have hr := continuous_real_toNNReal.comp_continuousOn
    (hc.comp NNReal.continuous_coe.continuousOn hmap)
  refine hr.congr (fun t ht ↦ ?_)
  simp only [Function.comp_def, intensityClock, intervalIntegral.integral_of_le
    (NNReal.coe_le_coe.mpr ht.1)]

/-- **An integrated clock is nondecreasing.** On an interval where its nonnegative rate is
integrable, the intensity accumulated from its left endpoint cannot decrease.

Source: derived here by monotonicity of integrals over nested sets. -/
theorem monotoneOn_intensityClock {a : ℝ≥0 → ℝ≥0} {s T : ℝ≥0}
    (h : IntegrableOn (fun v : ℝ ↦ (a v.toNNReal : ℝ)) (Icc (s : ℝ) (T : ℝ))) :
    MonotoneOn (intensityClock a s) (Icc s T) := by
  intro t _ u hu htu
  unfold intensityClock
  apply Real.toNNReal_mono
  apply setIntegral_mono_set (h.mono_set ?_) (Eventually.of_forall fun v ↦ NNReal.coe_nonneg _)
  · exact Eventually.of_forall fun _ hv ↦ ⟨hv.1, hv.2.trans (NNReal.coe_le_coe.mpr htu)⟩
  · exact fun _ hv ↦ ⟨hv.1.le, hv.2.trans (NNReal.coe_le_coe.mpr hu.2)⟩

/-- **The integrated clock before a rate change.** If a rate is constant in the interior of
$[s,t]$, the clock increment is the rate multiplied by $t-s$. The rates at the endpoints may
be different.

Source: derived here from the integral of a constant and null mass of the endpoints. -/
theorem intensityClock_eq_mul_of_const_on {a : ℝ≥0 → ℝ≥0} {s t c : ℝ≥0} (hst : s ≤ t)
    (ha : ∀ v ∈ Ioo s t, a v = c) : intensityClock a s t = c * (t - s) := by
  have hst' : (s : ℝ) ≤ t := NNReal.coe_le_coe.mpr hst
  have he : (∫ x in (s : ℝ)..(t : ℝ), (a x.toNNReal : ℝ)) =
      ∫ _ in (s : ℝ)..(t : ℝ), (c : ℝ) := by
    apply intervalIntegral.integral_congr_uIoo
    intro x hx
    rw [uIoo_of_le hst'] at hx
    have hx0 : 0 ≤ x := (NNReal.coe_nonneg s).trans hx.1.le
    have hx' : (x.toNNReal : ℝ) = x := Real.coe_toNNReal _ hx0
    exact congrArg NNReal.toReal (ha x.toNNReal
      ⟨NNReal.coe_lt_coe.mp (hx'.symm ▸ hx.1), NNReal.coe_lt_coe.mp (hx'.symm ▸ hx.2)⟩)
  unfold intensityClock
  rw [← intervalIntegral.integral_of_le hst', he, intervalIntegral.integral_const, smul_eq_mul]
  apply NNReal.coe_injective
  rw [Real.coe_toNNReal _ (mul_nonneg (sub_nonneg.mpr hst') (NNReal.coe_nonneg c)),
    NNReal.coe_mul, NNReal.coe_sub hst, mul_comm]

/-- **Integrated clocks add across a cut.** If the nonnegative intensity is integrable from
$s$ to $u$ and $s\le t\le u$, integrating from $s$ to $t$ and then from $t$ to $u$ gives the
same clock increment as integrating from $s$ to $u$.

Source: derived here by additivity of the interval integral. -/
theorem intensityClock_add_adjacent {a : ℝ≥0 → ℝ≥0} {s t u : ℝ≥0} (hst : s ≤ t) (htu : t ≤ u)
    (h : IntegrableOn (fun v : ℝ ↦ (a v.toNNReal : ℝ)) (Icc (s : ℝ) (u : ℝ))) :
    intensityClock a s t + intensityClock a t u = intensityClock a s u := by
  let f (x : ℝ) := (a x.toNNReal : ℝ)
  have h₁ : (s : ℝ) ≤ t := NNReal.coe_le_coe.mpr hst
  have h₂ : (t : ℝ) ≤ u := NNReal.coe_le_coe.mpr htu
  have hi₁ : IntervalIntegrable f volume s t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le h₁).mpr
      (h.mono_set fun _ hx ↦ ⟨hx.1.le, hx.2.trans h₂⟩)
  have hi₂ : IntervalIntegrable f volume t u :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le h₂).mpr
      (h.mono_set fun _ hx ↦ ⟨h₁.trans hx.1.le, hx.2⟩)
  have hadd := intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂
  simp only [intervalIntegral.integral_of_le h₁, intervalIntegral.integral_of_le h₂,
    intervalIntegral.integral_of_le (h₁.trans h₂)] at hadd
  unfold intensityClock
  change (∫ x in Ioc (s : ℝ) (t : ℝ), f x).toNNReal +
    (∫ x in Ioc (t : ℝ) (u : ℝ), f x).toNNReal =
    (∫ x in Ioc (s : ℝ) (u : ℝ), f x).toNNReal
  rw [← Real.toNNReal_add (integral_nonneg fun _ ↦ NNReal.coe_nonneg _)
    (integral_nonneg fun _ ↦ NNReal.coe_nonneg _), hadd]

lemma intensityClock_congr_Ioo {a b : ℝ≥0 → ℝ≥0} {s t : ℝ≥0} (hst : s ≤ t)
    (h : EqOn a b (Ioo s t)) : intensityClock a s t = intensityClock b s t := by
  have hst' : (s : ℝ) ≤ t := NNReal.coe_le_coe.mpr hst
  simp only [intensityClock, ← intervalIntegral.integral_of_le hst']
  congr 1
  apply intervalIntegral.integral_congr_uIoo
  intro x hx
  rw [uIoo_of_le hst'] at hx
  have hx0 : 0 ≤ x := (NNReal.coe_nonneg s).trans hx.1.le
  have hx' : (x.toNNReal : ℝ) = x := Real.coe_toNNReal _ hx0
  exact congrArg NNReal.toReal (h ⟨NNReal.coe_lt_coe.mp (hx'.symm ▸ hx.1),
    NNReal.coe_lt_coe.mp (hx'.symm ▸ hx.2)⟩)

end WantedExt.Biology.LocalCommonReactionPathWanted
