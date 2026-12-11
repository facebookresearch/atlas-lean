/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Translation estimates for a weighted moving integral -/

@[expose] public section

open MeasureTheory Set

namespace intervalIntegral

/-- Let `a ≤ b` be real lags. Suppose `f` is interval integrable on every finite interval,
`|f| ≤ M`, and `w` is continuous, bounded by one in absolute value, and satisfies
`|w x - w y| ≤ D |x - y|`. The integral of `f u * w (t-u)` over `[t-b,t-a]` changes by at
most `M * (2 + D * (b-a)) * |t-s|`. The two moving endpoints each contribute one copy of `M`.

Sources: Derived here from the moving-window argument of Arlot, Marmi and Papini, *Coupling
the Yoccoz–Birkeland population model with price dynamics*, §4, proof of Proposition 4.2. -/
theorem abs_sub_weighted_movingIntegral_le {a b M D : ℝ} (hab : a ≤ b) {f w : ℝ → ℝ}
    (hf : ∀ u v, IntervalIntegrable f volume u v) (hfM : ∀ u, |f u| ≤ M)
    (hw : Continuous w) (hw1 : ∀ u, |w u| ≤ 1)
    (hwD : ∀ x y, |w x - w y| ≤ D * |x - y|) (t s : ℝ) :
    |(∫ u in t - b..t - a, f u * w (t - u)) - ∫ u in s - b..s - a, f u * w (s - u)| ≤
      M * (2 + D * (b - a)) * |t - s| := by
  let g (r u : ℝ) := f u * w (r - u)
  have hi (r u v : ℝ) : IntervalIntegrable (g r) volume u v :=
    (hf u v).mul_continuousOn (hw.comp (continuous_const.sub continuous_id)).continuousOn
  have hM := (abs_nonneg (f 0)).trans (hfM 0)
  have edge (r u v : ℝ) : |∫ x in u..v, g r x| ≤ M * |v - u| := by
    rw [← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le_const
    intro x _
    rw [Real.norm_eq_abs]
    calc |f x * w (r - x)| = |f x| * |w (r - x)| := abs_mul _ _
         _ ≤ M * 1 := mul_le_mul (hfM _) (hw1 _) (abs_nonneg _) hM
         _ = M := mul_one _
  have ends : |(∫ x in t - b..t - a, g t x) - ∫ x in s - b..s - a, g t x| ≤
      M * |t - s| + M * |t - s| := by
    rw [integral_interval_sub_interval_comm' (hi ..) (hi ..) (hi ..)]
    refine (abs_sub_le _ 0 _).trans ?_
    simpa only [sub_zero, zero_sub, abs_neg, sub_sub_sub_cancel_right] using
      add_le_add (edge t (s - a) (t - a)) (edge t (s - b) (t - b))
  have mid : |(∫ x in s - b..s - a, g t x) - ∫ x in s - b..s - a, g s x| ≤
      (M * (D * |t - s|)) * (b - a) := by
    rw [← integral_sub (hi ..) (hi ..)]
    have h := norm_integral_le_of_norm_le_const (a := s - b) (b := s - a)
      (C := M * (D * |t - s|)) (f := fun u => g t u - g s u) (by
        intro u _
        change |f u * w (t - u) - f u * w (s - u)| ≤ _
        rw [← mul_sub, abs_mul]
        exact mul_le_mul (hfM _)
          (by simpa only [sub_sub_sub_cancel_right] using hwD (t - u) (s - u))
          (abs_nonneg _) hM)
    simpa only [Real.norm_eq_abs, show s - a - (s - b) = b - a by ring,
      abs_of_nonneg (sub_nonneg.mpr hab)]
      using h
  change |(∫ x in t - b..t - a, g t x) - ∫ x in s - b..s - a, g s x| ≤ _
  calc _ ≤ |(∫ x in t - b..t - a, g t x) - ∫ x in s - b..s - a, g t x| +
      |(∫ x in s - b..s - a, g t x) - ∫ x in s - b..s - a, g s x| := abs_sub_le _ _ _
       _ ≤ _ := (add_le_add ends mid).trans_eq (by ring)

/-- Let `a ≤ c ≤ b`. Suppose `w` is continuous, nonnegative at `c` and antitone on `[a,b]`.
If `r` is integrable there, takes values in `[0,1]` there, and has integral at least `b-c`,
then the integral of `r w` over `[a,b]` is at least the unweighted integral of `w` on `[c,b]`.

Sources: Derived here by comparing with the indicator of `[c,b]` at the threshold `w c`,
for the seasonal mass estimate of Arlot, Marmi and Papini, §2, Theorem 2.1. -/
theorem integral_tail_le_integral_mul_of_antitone {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    {w r : ℝ → ℝ} (hw : Continuous w) (hanti : AntitoneOn w (Icc a b)) (hc : 0 ≤ w c)
    (hr : IntervalIntegrable r volume a b) (hr01 : ∀ x ∈ Icc a b, r x ∈ Icc 0 1)
    (hm : b - c ≤ ∫ x in a..b, r x) : (∫ x in c..b, w x) ≤ ∫ x in a..b, r x * w x := by
  have hL : IntervalIntegrable r volume a c := hr.mono_set (by
    rw [uIcc_of_le hac, uIcc_of_le (hac.trans hcb)]; exact Icc_subset_Icc_right hcb)
  have hR : IntervalIntegrable r volume c b := hr.mono_set (by
    rw [uIcc_of_le hcb, uIcc_of_le (hac.trans hcb)]; exact Icc_subset_Icc_left hac)
  have H₁ := integral_mono_on hac (hL.mul_const (w c)) (hL.mul_continuousOn hw.continuousOn)
    (fun x hx => mul_le_mul_of_nonneg_left
      (hanti ⟨hx.1, hx.2.trans hcb⟩ ⟨hac, hcb⟩ hx.2) (hr01 x ⟨hx.1, hx.2.trans hcb⟩).1)
  have H₂ := integral_mono_on hcb
    (((hw.intervalIntegrable c b).add (hR.mul_const (w c))).sub
      (intervalIntegrable_const (c := w c))) (hR.mul_continuousOn hw.continuousOn) (by
      intro x hx
      have h := hanti ⟨hac, hcb⟩ ⟨hac.trans hx.1, hx.2⟩ hx.1
      have h' := (hr01 x ⟨hac.trans hx.1, hx.2⟩).2
      change w x + r x * w c - w c ≤ r x * w x
      nlinarith [mul_nonneg (sub_nonneg.mpr h') (sub_nonneg.mpr h)])
  rw [integral_mul_const] at H₁
  rw [integral_sub ((hw.intervalIntegrable c b).add (hR.mul_const _)) intervalIntegrable_const,
    integral_add (hw.intervalIntegrable c b) (hR.mul_const _), integral_mul_const,
    integral_const, smul_eq_mul] at H₂
  rw [← integral_add_adjacent_intervals hL hR] at hm
  rw [← integral_add_adjacent_intervals (hL.mul_continuousOn hw.continuousOn)
    (hR.mul_continuousOn hw.continuousOn)]
  nlinarith [mul_le_mul_of_nonneg_right hm hc]

/-- Suppose `X` is first countable, `F x` is integrable over every finite real interval,
`|F x t| ≤ M` uniformly, and `x ↦ F x t` is continuous for each `t`. For continuous real
endpoints `l,r` on `X`, the integral of `F x` from `l x` to `r x` is continuous in `x`.
Continuity in the integration variable is not required.

Sources: Derived here by dominated convergence for parametric primitives; applied to the
seasonal coefficient of Arlot, Marmi and Papini, §2, Theorem 2.1. -/
theorem continuous_integral_varying_endpoints_of_bound {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] {F : X → ℝ → ℝ} {M : ℝ}
    (hi : ∀ x a b, IntervalIntegrable (F x) volume a b) (hM : ∀ x t, |F x t| ≤ M)
    (hc : ∀ t, Continuous fun x => F x t) {l r : X → ℝ} (hl : Continuous l) (hr : Continuous r) :
    Continuous fun x => ∫ t in l x..r x, F x t := by
  have prim {v : X → ℝ} (hv : Continuous v) : Continuous fun x => ∫ t in 0..v x, F x t := by
    apply continuous_iff_continuousAt.mpr
    intro x
    let a := min 0 (v x) - 1
    let b := max 0 (v x) + 1
    have H := continuousAt_parametric_primitive_of_dominated (μ := volume) (F := F)
      (fun _ => M) a b (a₀ := 0) (b₀ := v x) (x₀ := x)
      (fun q => (hi q a b).def'.aestronglyMeasurable)
      (.of_forall fun q => ae_of_all _ fun t => (Real.norm_eq_abs _).symm ▸ hM q t)
      intervalIntegrable_const (ae_of_all _ fun t => (hc t).continuousAt)
      ⟨by dsimp [a]; linarith [min_le_left 0 (v x)], by dsimp [b]; linarith [le_max_left 0 (v x)]⟩
      ⟨by dsimp [a]; linarith [min_le_right 0 (v x)], by dsimp [b]; linarith [le_max_right 0 (v x)]⟩
      (measure_singleton _)
    exact H.comp (f := fun y : X => (y, v y)) (continuousAt_id.prodMk hv.continuousAt)
  convert (prim hr).sub (prim hl) using 1
  exact funext fun x => (integral_interval_sub_left (hi x 0 (r x)) (hi x 0 (l x))).symm

end intervalIntegral
