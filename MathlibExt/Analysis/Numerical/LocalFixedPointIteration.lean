/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Local convergence of fixed-point iteration

A real fixed point with derivative of absolute value less than one attracts all sufficiently
close starting points. Any prescribed contraction factor strictly between the absolute
value of the derivative and one is valid on a sufficiently small closed interval. If an
orbit never hits the fixed point, its successive absolute errors have limiting ratio equal
to the absolute value of the derivative.

## References

* T. A. Driscoll and R. J. Braun, *Fundamentals of Numerical Computation*,
  [Section 4.2](https://fncbook.com/fixed-point), Theorem 4.2.1 and Corollary 4.2.1,
  equations (4.2.2)–(4.2.3) and Observation 4.2.1.
* D. Levy, *Introduction to Numerical Analysis*, 2021,
  [Section 2.2](https://www.math.umd.edu/~dlevy/resources/notes.pdf), Theorem 2.6 and remarks.
-/

open Filter Set
open scoped Topology

namespace MathlibExt.Analysis.Numerical.LocalFixedPointIteration

private theorem sub_abs_le_radius {p r x : ℝ} (hx : x ∈ Icc (p - r) (p + r)) :
    |x - p| ≤ r := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩

private theorem mem_Icc_of_sub_abs_le {p r x : ℝ} (hx : |x - p| ≤ r) :
    x ∈ Icc (p - r) (p + r) := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp hx
  exact ⟨by linarith, by linarith⟩

private theorem contract_of_deriv_bound {a b p r L : ℝ} {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Ioo a b)) (hI : Icc (p - r) (p + r) ⊆ Ioo a b)
    (hp : p ∈ Icc (p - r) (p + r)) (hfix : g p = p)
    (hL : ∀ y ∈ Icc (p - r) (p + r), |deriv g y| ≤ L)
    {x : ℝ} (hx : x ∈ Icc (p - r) (p + r)) :
    |g x - p| ≤ L * |x - p| := by
  have mvt {u v : ℝ} (hu : u ∈ Icc (p - r) (p + r)) (hv : v ∈ Icc (p - r) (p + r))
      (huv : u < v) : |g v - g u| ≤ L * |v - u| := by
    have hj : Icc u v ⊆ Icc (p - r) (p + r) := Icc_subset_Icc hu.1 hv.2
    obtain ⟨z, hz, he⟩ := exists_deriv_eq_slope g huv (hg.continuousOn.mono (hj.trans hI))
      ((hg.differentiableOn (by norm_num)).mono (Ioo_subset_Icc_self.trans (hj.trans hI)))
    have he' : g v - g u = deriv g z * (v - u) := by
      rw [he, div_mul_cancel₀ _ (sub_ne_zero.mpr huv.ne')]
    rw [he', abs_mul]
    exact mul_le_mul_of_nonneg_right (hL z (hj (Ioo_subset_Icc_self hz))) (abs_nonneg _)
  rcases lt_trichotomy p x with h | rfl | h
  · simpa only [hfix] using mvt hp hx h
  · simp [hfix]
  · have e : |g x - g p| ≤ L * |x - p| := by
      rw [abs_sub_comm (g x) (g p), abs_sub_comm x p]
      exact mvt hx hp h
    simpa only [hfix] using e

private theorem tendsto_ratio_of_tendsto {a b p : ℝ} {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Ioo a b)) (hp : p ∈ Ioo a b) (hfix : g p = p)
    {y : ℕ → ℝ} (hy : ∀ k, y k ∈ Ioo a b) (hne : ∀ k, y k ≠ p)
    (ht : Tendsto y atTop (𝓝 p)) :
    Tendsto (fun k => |g (y k) - p| / |y k - p|) atTop (𝓝 |deriv g p|) := by
  have hsec (k : ℕ) : ∃ z ∈ uIoo p (y k), g (y k) - p = deriv g z * (y k - p) := by
    have hsub : uIcc p (y k) ⊆ Ioo a b := by
      intro z hz
      rw [uIcc, mem_Icc] at hz
      exact ⟨(lt_min hp.1 (hy k).1).trans_le hz.1, hz.2.trans_lt (max_lt hp.2 (hy k).2)⟩
    have hfirst : ContDiffOn ℝ 1 g (Ioo a b) := hg.of_le (by norm_num)
    obtain ⟨z, hz, hz'⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 0) (hne k).symm
      (hfirst.mono hsub)
    refine ⟨z, hz, ?_⟩
    simpa only [taylor_within_zero_eval, hfix, zero_add, iteratedDeriv_one, pow_one,
      Nat.factorial_one, Nat.cast_one, div_one] using hz'
  choose z hz he using hsec
  have hzt : Tendsto z atTop (𝓝 p) := by
    rw [Metric.tendsto_atTop] at ht ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := ht ε hε
    refine ⟨N, fun k hk => lt_of_le_of_lt ?_ (hN k hk)⟩
    have hz' : z k ∈ uIcc p (y k) := uIoo_subset_uIcc_self (hz k)
    simpa only [Real.dist_eq] using abs_sub_left_of_mem_uIcc hz'
  have hd : ContinuousAt (deriv g) p :=
    (hg.continuousOn_deriv_of_isOpen isOpen_Ioo (by norm_num)).continuousAt (isOpen_Ioo.mem_nhds hp)
  refine (continuous_abs.continuousAt.tendsto.comp (hd.tendsto.comp hzt)).congr fun k => ?_
  change |deriv g (z k)| = |g (y k) - p| / |y k - p|
  rw [he k, abs_mul, mul_div_cancel_right₀ _ (abs_ne_zero.mpr (sub_ne_zero.mpr (hne k)))]

/-- **Local convergence of fixed-point iteration.** Suppose `g` is twice continuously
differentiable on the open interval `(a,b)`, fixes `p` in that interval, and
`|deriv g p| < L < 1`. There is a closed interval of positive radius about `p` inside `(a,b)`
on which all iterations of `g` stay in the interval. The absolute error after `k` steps is
at most `L^k` times the initial error, and the iterates tend to `p`. For an orbit that never
hits `p`, the ratio of successive absolute errors tends to `|deriv g p|`, including zero
when the derivative vanishes. The initial point is the zeroth iterate. -/
public theorem local_fixedPoint_iteration {a b p L : ℝ} {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Ioo a b)) (hp : p ∈ Ioo a b) (hfix : g p = p)
    (hL : |deriv g p| < L) (hL₁ : L < 1) :
    ∃ r > 0, Icc (p - r) (p + r) ⊆ Ioo a b ∧
      ∀ x ∈ Icc (p - r) (p + r),
        (∀ k : ℕ, (g^[k]) x ∈ Icc (p - r) (p + r) ∧ |(g^[k]) x - p| ≤ L ^ k * |x - p|) ∧
        Tendsto (fun k : ℕ => (g^[k]) x) atTop (𝓝 p) ∧
        ((∀ k : ℕ, (g^[k]) x ≠ p) →
          Tendsto (fun k : ℕ => |(g^[k + 1]) x - p| / |(g^[k]) x - p|)
            atTop (𝓝 |deriv g p|)) := by
  have hL₀ : 0 ≤ L := (abs_nonneg _).trans hL.le
  have hIp : Ioo a b ∈ 𝓝 p := isOpen_Ioo.mem_nhds hp
  have hd : ContinuousAt (deriv g) p :=
    (hg.continuousOn_deriv_of_isOpen isOpen_Ioo (by norm_num)).continuousAt hIp
  have hnear : Ioo a b ∩ (fun y => |deriv g y|) ⁻¹' Iio L ∈ 𝓝 p :=
    inter_mem hIp ((continuous_abs.continuousAt.comp hd).tendsto (Iio_mem_nhds hL))
  obtain ⟨s, hs, hball⟩ := Metric.mem_nhds_iff.mp hnear
  let r := s / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hnear' : Icc (p - r) (p + r) ⊆ Ioo a b ∩ (fun y => |deriv g y|) ⁻¹' Iio L := by
    intro x hx
    apply hball
    rw [Metric.mem_ball, Real.dist_eq]
    exact (sub_abs_le_radius hx).trans_lt (by dsimp [r]; linarith)
  have hI : Icc (p - r) (p + r) ⊆ Ioo a b := fun _ hx => (hnear' hx).1
  have hmem : p ∈ Icc (p - r) (p + r) := mem_Icc_of_sub_abs_le (by simpa using hr.le)
  have he {x : ℝ} (hx : x ∈ Icc (p - r) (p + r)) : |g x - p| ≤ L * |x - p| :=
    contract_of_deriv_bound hg hI hmem hfix (fun y hy => ((hnear' hy).2 : _ < L).le) hx
  refine ⟨r, hr, hI, fun x hx => ?_⟩
  have hb (k : ℕ) : (g^[k]) x ∈ Icc (p - r) (p + r) ∧ |(g^[k]) x - p| ≤ L ^ k * |x - p| := by
    induction k with
    | zero => exact ⟨hx, by simp⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨mem_Icc_of_sub_abs_le ((he ih.1).trans ?_), (he ih.1).trans ?_⟩
      · calc
          L * |(g^[k]) x - p| ≤ L * r := mul_le_mul_of_nonneg_left (sub_abs_le_radius ih.1) hL₀
          _ ≤ r := by nlinarith [mul_nonneg (sub_nonneg.mpr hL₁.le) hr.le]
      · rw [pow_succ', mul_assoc]
        exact mul_le_mul_of_nonneg_left ih.2 hL₀
  have ht : Tendsto (fun k : ℕ => (g^[k]) x) atTop (𝓝 p) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (g := fun k : ℕ => L ^ k * |x - p|) (fun _ => dist_nonneg) (fun k => ?_) ?_
    · simpa only [Real.dist_eq] using (hb k).2
    · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hL₀ hL₁).mul_const |x - p|
  refine ⟨hb, ht, fun hne => ?_⟩
  simpa only [Function.iterate_succ_apply'] using
    tendsto_ratio_of_tendsto hg hp hfix (fun k => hI (hb k).1) hne ht

end MathlibExt.Analysis.Numerical.LocalFixedPointIteration
