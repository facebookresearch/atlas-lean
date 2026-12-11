/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.Order.Interval.Set.Group

/-!
# Derivative energy controls increments on disjoint intervals

An increment divided by the interval length is the average derivative. Jensen's inequality
bounds the energy of this slope by the integral of the derivative energy on the cell. Since
the cells are disjoint, their contributions can be added without counting any part twice.
-/

public section

open MeasureTheory Set Filter Real intervalIntegral
open scoped ENNReal

namespace MeasureTheory

private lemma cell_bound {p a b : ℝ} (hp : 1 ≤ p) (hab : a < b) {f : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hi : IntegrableOn (fun x ↦ |deriv f x| ^ p) (Ioc a b)) :
    (b - a) * (|f b - f a| / (b - a)) ^ p ≤ ∫ x in Ioc a b, |deriv f x| ^ p := by
  have hlen := sub_pos.mpr hab
  have hd := hf.intervalIntegrable_deriv.1
  have hJ := (convexOn_rpow hp).map_set_average_le (μ := volume) (t := Ioc a b)
    (f := fun x ↦ |deriv f x|) (continuous_rpow_const (zero_le_one.trans hp)).continuousOn
    isClosed_Ici (by simp [Real.volume_Ioc, hab]) (by simp [Real.volume_Ioc])
    (Eventually.of_forall fun x ↦ abs_nonneg (deriv f x)) hd.abs hi
  simp only [setAverage_eq, Real.volume_real_Ioc, max_eq_left hlen.le, smul_eq_mul] at hJ
  have hft := hf.integral_deriv_eq_sub
  rw [integral_of_le hab.le] at hft
  have hg : |f b - f a| ≤ ∫ x in Ioc a b, |deriv f x| := by
    simpa only [hft, Real.norm_eq_abs] using
      norm_integral_le_integral_norm (μ := volume.restrict (Ioc a b)) (deriv f)
  have hh : (|f b - f a| / (b - a)) ^ p ≤ (b - a)⁻¹ * ∫ x in Ioc a b, |deriv f x| ^ p := by
    refine le_trans (Real.rpow_le_rpow (div_nonneg (abs_nonneg _) hlen.le) ?_
      (zero_le_one.trans hp)) hJ
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hg (inv_nonneg.mpr hlen.le)
  calc (b - a) * _ ≤ (b - a) * ((b - a)⁻¹ * ∫ x in Ioc a b, |deriv f x| ^ p) :=
         mul_le_mul_of_nonneg_left hh hlen.le
       _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hlen.ne', one_mul]

/-- **Disjoint interval slopes have total energy bounded by the derivative energy.**
Fix a real $p\ge1$ and countably many disjoint half-open intervals $(a_i,b_i]$ of positive
length $h_i$. Let $f$ be real-valued and absolutely continuous on each closed interval
$[a_i,b_i]$, with $|f'|^p$ Lebesgue integrable on their union of half-open intervals.
The terms $h_i|(f(b_i)-f(a_i))/h_i|^p$ form a summable family. Their sum is at most the
integral of $|f'|^p$ on that union; no bound on the lengths or separation is required.

Source: derived here. The unit-grid question is posed as an exercise in Richard F. Bass,
*Real Analysis for Graduate Students*, version 5.0, §15.5, Exercise 15.31, p. 160,
https://bass.math.uconn.edu/. The hint on pp. 445–446 applies Jensen or Hölder on each
unit interval and sums the resulting bounds. Nonuniform disjoint intervals and the
restriction to their union are treated here. -/
theorem summable_disjoint_interval_slope_energy {ι : Type*} [Countable ι] {a b : ι → ℝ}
    {p : ℝ} (hp : 1 ≤ p) (hab : ∀ i, a i < b i)
    (hd : Pairwise (fun i j ↦ Disjoint (Ioc (a i) (b i)) (Ioc (a j) (b j)))) {f : ℝ → ℝ}
    (hf : ∀ i, AbsolutelyContinuousOnInterval f (a i) (b i))
    (hi : IntegrableOn (fun x ↦ |deriv f x| ^ p) (⋃ i, Ioc (a i) (b i))) :
    let e := fun i ↦ (b i - a i) * (|f (b i) - f (a i)| / (b i - a i)) ^ p
    Summable e ∧ ∑' i, e i ≤ ∫ x in ⋃ i, Ioc (a i) (b i), |deriv f x| ^ p := by
  dsimp only
  have h := hasSum_integral_iUnion (fun _ ↦ measurableSet_Ioc) hd hi
  have hle (i : ι) := cell_bound hp (hab i) (hf i)
    (hi.mono_set (subset_iUnion (fun j ↦ Ioc (a j) (b j)) i))
  have hn (i : ι) : 0 ≤ (b i - a i) * (|f (b i) - f (a i)| / (b i - a i)) ^ p := by
    have hl := (hab i).le
    positivity
  have hs := h.summable.of_nonneg_of_le hn hle
  exact ⟨hs, (hs.tsum_le_tsum hle h.summable).trans_eq h.tsum_eq⟩

/-- **Integer increments are p-summable for locally absolutely continuous f with derivative in Lᵖ.**
Let $1\le p<\infty$. If $f:\mathbb R\to\mathbb R$ is absolutely continuous on every bounded
closed interval and its derivative lies in $L^p(\mathbb R)$, then the sum over integers $n$
of $|f(n+1)-f(n)|^p$ is finite. It is bounded by the integral of $|f'|^p$ on the real line.

Source: summability is posed as an exercise in Richard F. Bass, *Real Analysis for Graduate
Students*, version 5.0, §15.5, Exercise 15.31, p. 160, https://bass.math.uconn.edu/.
The hint on pp. 445–446 gives the unit-interval derivative estimate and sums it over the
integer grid. -/
theorem summable_integer_increments_of_memLp_deriv {p : ℝ} (hp : 1 ≤ p) {f : ℝ → ℝ}
    (hf : ∀ a b : ℝ, a ≤ b → AbsolutelyContinuousOnInterval f a b)
    (hg : MemLp (deriv f) (ENNReal.ofReal p)) :
    Summable (fun n : ℤ ↦ |f ((n : ℝ) + 1) - f n| ^ p) ∧
      ∑' n : ℤ, |f ((n : ℝ) + 1) - f n| ^ p ≤ ∫ x, |deriv f x| ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hi : Integrable (fun x ↦ |deriv f x| ^ p) := by
    simpa only [ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs] using
      hg.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hp0) ENNReal.ofReal_ne_top
  have hd : Pairwise (fun i j : ℤ ↦ Disjoint (Ioc (i : ℝ) (i + 1)) (Ioc (j : ℝ) (j + 1))) := by
    simpa only [zero_add] using pairwise_disjoint_Ioc_add_intCast (0 : ℝ)
  have h := summable_disjoint_interval_slope_energy hp
    (fun i : ℤ ↦ show (i : ℝ) < i + 1 by linarith) hd (fun i ↦ hf _ _ (by linarith))
    hi.integrableOn
  have hu : (⋃ i : ℤ, Ioc (i : ℝ) (i + 1)) = univ := by
    simpa only [zero_add] using iUnion_Ioc_add_intCast (0 : ℝ)
  simpa [hu] using h

end MeasureTheory
