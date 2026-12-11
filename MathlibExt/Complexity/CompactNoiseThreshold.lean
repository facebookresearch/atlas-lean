/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open MeasureTheory Real Set Function
open scoped ContDiff Interval Topology

/-- **Smoothing a threshold with compact noise gives exact plateaus and derivative control.**
Take a smooth nonnegative density $b$ vanishing for $|y|\ge1$, with integral one. For
threshold $u$ and scale $s>0$, the smoothed acceptance is its cumulative integral up to
$(u-x)/s$. This decreases weakly from one to zero, with exact plateaus outside
$(u-s,u+s)$. Its derivative of order $k+1$ equals the order-$k$ derivative of the density
at the scaled argument times $(-1/s)^{k+1}$. The resulting uniform bound depends only on
$b,k$ and scales as $s^{-(k+1)}$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 11.41(b), p. 381, which asks about smoothing a threshold by the
compactly supported noise of Exercise 11.40. The plateau identities, monotonicity, smoothness
and scaled derivative estimates are proved here for any smooth probability density supported on
the same interval. -/
theorem compact_noise_threshold (b : ℝ → ℝ) (hs : ContDiff ℝ ∞ b) (hp : ∀ x, 0 ≤ b x)
    (supp : ∀ x, 1 ≤ |x| → b x = 0) (unit : (∫ y in (-1 : ℝ)..1, b y) = 1) :
    let F := fun u s x : ℝ => ∫ y in (-1:ℝ)..((u-x)/s), b y
    (∀ u s : ℝ, 0 < s → ContDiff ℝ ∞ (F u s) ∧ Antitone (F u s) ∧
      (∀ x ≤ u-s, F u s x = 1) ∧ (∀ x ≥ u+s, F u s x = 0)) ∧
      ∀ k : ℕ, ∃ C : ℝ, ∀ u s : ℝ, 0 < s → ∀ x : ℝ,
        iteratedDeriv (k+1) (F u s) x = (-(1/s))^(k+1) * iteratedDeriv k b ((u-x)/s) ∧
          |iteratedDeriv (k+1) (F u s) x| ≤ C/s^(k+1) := by
  intro F; let H x := ∫ y in (-1:ℝ)..x,b y
  have d x : HasDerivAt H (b x) x := intervalIntegral.integral_hasDerivAt_right
    (hs.continuous.intervalIntegrable ..)
    hs.continuous.stronglyMeasurable.stronglyMeasurableAtFilter
    hs.continuous.continuousAt
  have der : deriv H = b := funext fun x => (d x).deriv
  have smooth : ContDiff ℝ ∞ H := contDiff_infty_iff_deriv.mpr
    ⟨fun x => (d x).differentiableAt,der ▸ hs⟩
  have mono : Monotone H := monotone_of_deriv_nonneg (fun x => (d x).differentiableAt)
    (fun x => der ▸ hp x)
  have low {z : ℝ} (hz : z ≤ -1) : H z = 0 := by
    dsimp only [H]; rw [intervalIntegral.integral_symm]
    have h : (∫ y in z..(-1:ℝ),b y) = ∫ y in z..(-1:ℝ),(0:ℝ) := by
      apply intervalIntegral.integral_congr; intro y hy; rw [uIcc_of_le hz] at hy
      exact supp _ (by rw [abs_of_nonpos (by linarith [hy.2])]; linarith [hy.2])
    simp [h]
  have high {z : ℝ} (hz : 1 ≤ z) : H z = 1 := by
    dsimp only [H]; rw [← intervalIntegral.integral_add_adjacent_intervals
      (hs.continuous.intervalIntegrable (-1) 1) (hs.continuous.intervalIntegrable 1 z),unit]
    have h : (∫ y in (1:ℝ)..z,b y) = ∫ y in (1:ℝ)..z,(0:ℝ) := by
      apply intervalIntegral.integral_congr; intro y hy; rw [uIcc_of_le hz] at hy
      exact supp _ (hy.1.trans (le_abs_self _))
    simp [h]
  constructor
  · intro u s pos; refine ⟨smooth.comp (by fun_prop),?_,?_,?_⟩
    · intro x y le; exact mono (div_le_div_of_nonneg_right (by linarith) pos.le)
    · intro x hx; apply high; apply (le_div_iff₀ pos).mpr; linarith
    · intro x hx; apply low; apply (div_le_iff₀ pos).mpr; linarith
  · have comp : HasCompactSupport b := HasCompactSupport.of_support_subset_isCompact
        (isCompact_Icc (α := ℝ) (a := -1) (b := 1)) (by
      intro x hx; by_contra h; exact hx (supp x (by
        contrapose! h; exact ⟨(abs_lt.mp h).1.le,(abs_lt.mp h).2.le⟩)))
    have ck k : HasCompactSupport (iteratedDeriv k b) := by
      induction k with
      | zero => simpa using comp
      | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv
    intro k; obtain ⟨C,hC⟩ := (ck k).exists_bound_of_continuous
      (hs.continuous_iteratedDeriv k (by simp))
    refine ⟨C,?_⟩; intro u s pos x
    have form : F u s = fun x => (fun t => H (s⁻¹*t)) (u-x) := by
      funext y; dsimp only [F,H]; rw [div_eq_inv_mul]
    rw [form,iteratedDeriv_comp_const_sub (k+1) (fun t => H (s⁻¹*t)) u,
      iteratedDeriv_comp_const_mul (smooth.of_le (by simp))]
    have d' : iteratedDeriv (k+1) H = iteratedDeriv k b := by rw [iteratedDeriv_succ',der]
    simp only [d',smul_eq_mul,div_eq_inv_mul,mul_one]
    constructor
    · rw [neg_eq_neg_one_mul (s⁻¹),mul_pow]; ring
    · rw [abs_mul,abs_mul,abs_pow,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_inv,abs_of_pos pos]
      have h := hC (s⁻¹*(u-x)); rw [Real.norm_eq_abs] at h
      rw [inv_pow]; exact mul_le_mul_of_nonneg_left h (by positivity)

end MathlibExt.Complexity
