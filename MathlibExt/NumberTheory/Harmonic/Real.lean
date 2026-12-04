/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Harmonic numbers at real arguments

The integral definition used here and its agreement with the harmonic numbers at natural
arguments are promoted from the Formal-Math repository's FormalizedPapers formalization of Mamageishvili,
Mihalák and Montemezzani, *An H(n/2) Upper Bound on the Price of Stability of Undirected
Network Design Games* (arXiv:1406.3597, Section 2).
-/

namespace Real

/-- The harmonic numbers extended to nonnegative real arguments by an interval integral.
For `x ≤ -1` the integrand is not interval-integrable and the integral takes the junk value `0`. -/
@[expose] public noncomputable def harmonicNumber (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, (1 - t ^ x) / (1 - t)

/-- The integral formula for the real extension of the harmonic numbers. -/
public theorem harmonicNumber_eq_integral (x : ℝ) :
    harmonicNumber x = ∫ t in (0 : ℝ)..1, (1 - t ^ x) / (1 - t) := rfl

private lemma harmonic_integrand_nat (m : ℕ) {t : ℝ} (ht : t ≠ 1) :
    (1 - t ^ (m : ℝ)) / (1 - t) = ∑ j ∈ Finset.range m, t ^ j := by
  rw [Real.rpow_natCast, geom_sum_eq ht]
  field_simp
  ring

private lemma harmonic_integrand_bound {x t : ℝ} (hx : 0 ≤ x) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ (1 - t ^ x) / (1 - t) ∧
      (1 - t ^ x) / (1 - t) ≤ (⌈x⌉₊ : ℝ) := by
  have hl : 0 ≤ (1 - t ^ x) / (1 - t) :=
    div_nonneg (sub_nonneg.mpr (Real.rpow_le_one ht.1 ht.2 hx)) (sub_nonneg.mpr ht.2)
  refine ⟨hl, ?_⟩
  by_cases h1 : t = 1
  · simp [h1]
  have hp : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht.2 h1)
  calc
    _ ≤ (1 - t ^ (⌈x⌉₊ : ℝ)) / (1 - t) := by
      apply div_le_div_of_nonneg_right _ hp.le
      exact sub_le_sub_left
        (Real.rpow_le_rpow_of_exponent_ge' ht.1 ht.2 hx (Nat.le_ceil x)) 1
    _ = ∑ j ∈ Finset.range ⌈x⌉₊, t ^ j := harmonic_integrand_nat _ h1
    _ ≤ ∑ _j ∈ Finset.range ⌈x⌉₊, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      exact pow_le_one₀ ht.1 ht.2
    _ = _ := by simp

private lemma harmonic_integrable {x : ℝ} (hx : 0 ≤ x) :
    IntervalIntegrable (fun t : ℝ => (1 - t ^ x) / (1 - t)) MeasureTheory.volume 0 1 := by
  have hm : Measurable (fun t : ℝ => (1 - t ^ x) / (1 - t)) :=
    (measurable_const.sub (Real.continuous_rpow_const hx).measurable).div
      (measurable_const.sub measurable_id)
  apply (intervalIntegrable_const (c := (⌈x⌉₊ : ℝ))).mono_fun' hm.aestronglyMeasurable
  filter_upwards [MeasureTheory.ae_restrict_mem (s := Set.uIoc (0 : ℝ) 1)
    measurableSet_uIoc] with t ht
  have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by
    rw [Set.uIoc_of_le (by norm_num)] at ht
    exact ⟨ht.1.le, ht.2⟩
  obtain ⟨hl, hu⟩ := harmonic_integrand_bound hx ht'
  simpa only [Real.norm_eq_abs, abs_of_nonneg hl] using hu

/-- At a natural argument the real extension agrees with the harmonic number. -/
@[simp] public theorem harmonicNumber_natCast (m : ℕ) :
    harmonicNumber (m : ℝ) = (harmonic m : ℝ) := by
  unfold harmonicNumber
  calc
    _ = ∫ t in (0 : ℝ)..1, ∑ j ∈ Finset.range m, t ^ j := by
      apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
      intro t ht
      exact harmonic_integrand_nat m ht.2.ne
    _ = ∑ j ∈ Finset.range m, ∫ t in (0 : ℝ)..1, t ^ j :=
      intervalIntegral.integral_finsetSum fun j hj => (continuous_id.pow j).intervalIntegrable _ _
    _ = (harmonic m : ℝ) := by
      simp only [integral_pow, one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
      simp [harmonic, one_div]

/-- The real extension is monotone on the nonnegative reals. -/
public theorem monotoneOn_harmonicNumber : MonotoneOn harmonicNumber (Set.Ici 0) := by
  intro x hx y _ hxy
  apply intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num)
    (harmonic_integrable hx) (harmonic_integrable (hx.trans hxy))
  intro t ht
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr ht.2.le)
  exact sub_le_sub_left (Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le hxy) 1

end Real
