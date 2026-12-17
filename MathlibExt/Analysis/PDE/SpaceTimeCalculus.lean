/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Tactic.NormNum

/-!
# Calculus of jointly smooth space-time fields

For a field `u : ℝ → ℝ → ℝ` of time and space whose uncurried form is jointly `C^n` on `ℝ × ℝ`,
this file gives the derivatives of its time and space slices, the joint regularity of its partial
derivatives, and the time derivative of its integral over a fixed spatial interval. It also
integrates the logarithmic derivative of a positive `C¹` function over an interval.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ContDiff Topology Interval

namespace MathlibExt.Analysis.PDE.SpaceTimeCalculus

/-- If `u` is jointly `C^n` on `ℝ × ℝ` with `n ≠ 0`, then every time slice `u t` has the
derivative `deriv (u t) x` at every point `x`. -/
theorem hasDerivAt_slice_x {u : ℝ → ℝ → ℝ} {n : ℕ∞ω}
    (hu : ContDiff ℝ n (Function.uncurry u)) (hn : n ≠ 0) (t x : ℝ) :
    HasDerivAt (u t) (deriv (u t) x) x := by
  exact ((hu.differentiable hn).comp
    ((differentiable_const t).prodMk differentiable_id) x).hasDerivAt

/-- If `u` is jointly `C^n` on `ℝ × ℝ` with `n ≠ 0`, then every space slice `s ↦ u s x` has the
derivative `deriv (fun s => u s x) t` at every time `t`. -/
theorem hasDerivAt_slice_t {u : ℝ → ℝ → ℝ} {n : ℕ∞ω}
    (hu : ContDiff ℝ n (Function.uncurry u)) (hn : n ≠ 0) (t x : ℝ) :
    HasDerivAt (fun s => u s x) (deriv (fun s => u s x) t) t := by
  exact ((hu.differentiable hn).comp
    (differentiable_id.prodMk (differentiable_const x)) t).hasDerivAt

/-- If `u` is jointly `C^n` on `ℝ × ℝ`, `n ≠ 0` and `m + 1 ≤ n`, then the spatial partial
derivative `(t, x) ↦ deriv (u t) x` is jointly `C^m`. -/
theorem contDiff_dx {u : ℝ → ℝ → ℝ} {m n : ℕ∞ω}
    (hu : ContDiff ℝ n (Function.uncurry u)) (hn : n ≠ 0) (hm : m + 1 ≤ n) :
    ContDiff ℝ m (Function.uncurry (fun t x => deriv (u t) x)) := by
  have heq : Function.uncurry (fun t x => deriv (u t) x) =
      (fun p => fderiv ℝ (Function.uncurry u) p (0, 1)) := by
    funext p
    have h := (hu.differentiable hn p).hasFDerivAt.comp_hasDerivAt p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))
    exact h.deriv
  rw [heq]
  exact (hu.fderiv_right hm).clm_apply contDiff_const

/-- If `u` is jointly `C^n` on `ℝ × ℝ`, `n ≠ 0` and `m + 1 ≤ n`, then the time partial
derivative `(t, x) ↦ deriv (fun s => u s x) t` is jointly `C^m`. -/
theorem contDiff_dt {u : ℝ → ℝ → ℝ} {m n : ℕ∞ω}
    (hu : ContDiff ℝ n (Function.uncurry u)) (hn : n ≠ 0) (hm : m + 1 ≤ n) :
    ContDiff ℝ m (Function.uncurry (fun t x => deriv (fun s => u s x) t)) := by
  have heq : Function.uncurry (fun t x => deriv (fun s => u s x) t) =
      (fun p => fderiv ℝ (Function.uncurry u) p (1, 0)) := by
    funext p
    have h := (hu.differentiable hn p).hasFDerivAt.comp_hasDerivAt p.1
      ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))
    exact h.deriv
  rw [heq]
  exact (hu.fderiv_right hm).clm_apply contDiff_const

/-- **Differentiation under the integral sign in time.** If `u` is jointly `C²` on `ℝ × ℝ`, then
`s ↦ ∫ y in a..b, u s y` has the derivative `∫ y in a..b, deriv (fun s => u s y) t` at every
time `t`. -/
theorem hasDerivAt_integral_time {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (a b t : ℝ) :
    HasDerivAt (fun s => ∫ y in a..b, u s y)
      (∫ y in a..b, deriv (fun s => u s y) t) t := by
  have hdt := (contDiff_dt hu (by norm_num) (m := 1) (by norm_num)).continuous
  have hK : IsCompact (Metric.closedBall t 1 ×ˢ uIcc a b) :=
    (isCompact_closedBall t 1).prod isCompact_uIcc
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hdt.continuousOn
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := u) (F' := fun s y => deriv (fun r => u r y) s)
    (bound := fun _ => M) (s := Metric.ball t 1)
    (Metric.ball_mem_nhds t (by norm_num)) ?_ ?_ ?_ ?_ ?_ ?_).2
  · filter_upwards with s
    exact (hu.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact (hu.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b
  · exact (hdt.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards with y hy s hs
    exact hM (s, y) ⟨Metric.ball_subset_closedBall hs, uIoc_subset_uIcc hy⟩
  · exact continuous_const.intervalIntegrable a b
  · filter_upwards with y _ s _
    exact hasDerivAt_slice_t hu (by norm_num) s y

/-- For a positive `C¹` function `f`, the oriented interval integral of the logarithmic derivative
`deriv f / f` from `a` to `b` is `log (f b) - log (f a)`. -/
theorem integral_logarithmic_derivative (f : ℝ → ℝ)
    (hf : ContDiff ℝ 1 f) (hp : ∀ x, 0 < f x) (a b : ℝ) :
    (∫ y in a..b, deriv f y / f y) = Real.log (f b) - Real.log (f a) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro y _
    exact (hf.differentiable (by norm_num) y).hasDerivAt.log (ne_of_gt (hp y))
  · exact ((hf.continuous_deriv (by norm_num)).div hf.continuous
      (fun y => ne_of_gt (hp y))).intervalIntegrable a b
end MathlibExt.Analysis.PDE.SpaceTimeCalculus
