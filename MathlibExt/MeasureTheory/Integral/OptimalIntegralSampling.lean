/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith

/-! # Optimal integral recovery from samples of a Lipschitz function

The integral of the distance to the sample set is the exact worst-case error for unit Lipschitz
functions, even when a reconstruction rule may depend nonlinearly on the observed values.
-/

public section

open Set Metric MeasureTheory

namespace intervalIntegral

private lemma integral_gap {a b : ℝ} (hab : a ≤ b) {S : Set ℝ} (hs : S.Nonempty)
    (hS : S ⊆ Icc a b) {f g : ℝ → ℝ} (hf : LipschitzOnWith 1 f (Icc a b))
    (hg : LipschitzOnWith 1 g (Icc a b)) (he : EqOn f g S) :
    |(∫ x in a..b, f x) - ∫ x in a..b, g x| ≤ 2 * ∫ x in a..b, infDist x S := by
  have hd (x : ℝ) (hx : x ∈ Icc a b) : |f x - g x| ≤ 2 * infDist x S := by
    suffices h : |f x - g x| / 2 ≤ infDist x S by linarith
    apply (le_infDist hs).mpr
    intro y hy
    have h₁ := hf.dist_le_mul x hx y (hS hy)
    have h₂ := hg.dist_le_mul y (hS hy) x hx
    have ht := dist_triangle (f x) (f y) (g x)
    rw [he hy] at ht h₁
    simp only [NNReal.coe_one, one_mul, dist_comm y x] at h₁ h₂
    rw [Real.dist_eq] at ht
    linarith
  have hfi := hf.continuousOn.intervalIntegrable_of_Icc (μ := volume) hab
  have hgi := hg.continuousOn.intervalIntegrable_of_Icc (μ := volume) hab
  rw [← integral_sub hfi hgi, ← intervalIntegral.integral_const_mul]
  refine (abs_integral_le_integral_abs hab).trans (integral_mono_on hab ?_ ?_ hd)
  · exact ((hf.continuousOn.sub hg.continuousOn).abs).intervalIntegrable_of_Icc hab
  · exact (continuous_const.mul (lipschitz_infDist_pt S).continuous).intervalIntegrable _ _

/-- **Sharp worst-case error for integrating a Lipschitz function from sample values.**
Let $a\le b$ and let $S\subseteq[a,b]$ be nonempty. Among all rules that estimate the integral
of a real 1-Lipschitz function on $[a,b]$ using only its values on $S$, the least attainable
uniform error bound is $\int_a^b \operatorname{dist}(x,S)\,dx$. No linearity of the rule is
required.

Source: proved here. Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/realanal.pdf),
v6.3, §5.1, Exercise 5.1.7, p. 189, asks for a partition giving small integral error for all
choices of tags for a given Riemann-integrable function. The fixed-sample worst-case formula for
the 1-Lipschitz class is derived here. -/
theorem isLeast_integral_sampling_error {a b : ℝ} (hab : a ≤ b) {S : Set ℝ} (hs : S.Nonempty)
    (hS : S ⊆ Icc a b) :
    IsLeast {e : ℝ | ∃ A : (S → ℝ) → ℝ, ∀ f : ℝ → ℝ, LipschitzOnWith 1 f (Icc a b) →
      |(∫ x in a..b, f x) - A (fun t => f t)| ≤ e} (∫ x in a..b, infDist x S) := by
  let R := ∫ x in a..b, infDist x S
  let vals (d : S → ℝ) := {I : ℝ | ∃ f : ℝ → ℝ, LipschitzOnWith 1 f (Icc a b) ∧
    (∀ t : S, f t = d t) ∧ (∫ x in a..b, f x) = I}
  constructor
  · refine ⟨fun d => sInf (vals d) + R, fun f hf => ?_⟩
    let I := ∫ x in a..b, f x
    let D := vals (fun t => f t)
    have hI : I ∈ D := ⟨f, hf, fun _ => rfl, rfl⟩
    have hlow (J : ℝ) (hJ : J ∈ D) : I - 2 * R ≤ J := by
      obtain ⟨g, hg, he, rfl⟩ := hJ
      have h := integral_gap hab hs hS hf hg (fun x hx => (he ⟨x, hx⟩).symm)
      change |I - _| ≤ 2 * R at h
      linarith [(abs_le.mp h).2]
    have h₁ := le_csInf ⟨I, hI⟩ hlow
    have h₂ := csInf_le (show BddBelow D from ⟨_, hlow⟩) hI
    change |I - (sInf D + R)| ≤ R
    rw [abs_le]; constructor <;> linarith
  · rintro e ⟨A, hA⟩
    let d (x : ℝ) := infDist x S
    have h₁ := hA d (lipschitz_infDist_pt S).lipschitzOnWith
    have h₂ := hA (-d) (lipschitz_infDist_pt S).neg.lipschitzOnWith
    have hz : (fun t : S => d t) = 0 := funext fun t => infDist_zero_of_mem t.property
    have hz' : (fun t : S => (-d) t) = 0 := by simp only [Pi.neg_apply, ← Pi.neg_def, hz, neg_zero]
    rw [hz] at h₁; rw [hz'] at h₂
    change |R - A 0| ≤ e at h₁
    change |(∫ x in a..b, -d x) - A 0| ≤ e at h₂
    rw [intervalIntegral.integral_neg] at h₂
    change |-R - A 0| ≤ e at h₂
    change R ≤ e; linarith [(abs_le.mp h₁).2, (abs_le.mp h₂).1]

private lemma one_site_radius {a b c : ℝ} (hc : c ∈ Icc a b) :
    (∫ x in a..b, infDist x {c}) = (b - a) ^ 2 / 4 + (c - (a + b) / 2) ^ 2 := by
  have hcont : Continuous (fun x : ℝ => dist x c) := continuous_id.dist continuous_const
  simp_rw [infDist_singleton]
  rw [← integral_add_adjacent_intervals (hcont.intervalIntegrable a c)
    (hcont.intervalIntegrable c b)]
  have hl : (∫ x in a..c, dist x c) = ∫ x in a..c, c - x := by
    apply integral_congr; rw [uIcc_of_le hc.1]
    intro x hx; change dist x c = c - x
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hx.2)]
  have hr : (∫ x in c..b, dist x c) = ∫ x in c..b, x - c := by
    apply integral_congr; rw [uIcc_of_le hc.2]
    intro x hx; change dist x c = x - c
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
  have hI (u v : ℝ) : IntervalIntegrable (fun x : ℝ => x) volume u v :=
    continuous_id.intervalIntegrable _ _
  have hC (u v : ℝ) : IntervalIntegrable (fun _ : ℝ => c) volume u v :=
    continuous_const.intervalIntegrable _ _
  rw [hl, hr, integral_sub (hC a c) (hI a c), integral_sub (hI c b) (hC c b)]
  simp only [integral_const, integral_id, smul_eq_mul]; ring

/-- **Exact error criterion for any one-sample integration rule.** Fix $a\le c\le b$ and write
$R=(b-a)^2/4+(c-(a+b)/2)^2$. Let $A:\mathbb R\to\mathbb R$ be any rule and $e\in\mathbb R$.
Its estimate $A(f(c))$ differs from $\int_a^b f$ by at most $e$ for every real 1-Lipschitz
function $f$ on $[a,b]$ if and only if $|(b-a)v-A(v)|+R\le e$ for every real $v$.

Source: proved here. Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/realanal.pdf),
v6.3, §5.1, Exercise 5.1.7, p. 189, concerns tagged-sum approximation for Riemann-integrable
functions. The exact error criterion for a prescribed one-sample rule is derived here. -/
theorem one_sample_integral_error_iff {a b c e : ℝ} (hc : c ∈ Icc a b) (A : ℝ → ℝ) :
    (∀ f : ℝ → ℝ, LipschitzOnWith 1 f (Icc a b) → |(∫ x in a..b, f x) - A (f c)| ≤ e) ↔
      ∀ v : ℝ, |(b - a) * v - A v| + ((b - a) ^ 2 / 4 + (c - (a + b) / 2) ^ 2) ≤ e := by
  let d (x : ℝ) := infDist x {c}
  have hL : LipschitzWith 1 d := lipschitz_infDist_pt _
  have hd : d c = 0 := infDist_zero_of_mem (mem_singleton c)
  have hab := hc.1.trans hc.2
  rw [← one_site_radius hc]
  constructor
  · intro h v
    have hp : LipschitzWith 1 (fun x => v + d x) := by
      refine lipschitzWith_iff_dist_le_mul.mpr fun x y => ?_
      simpa only [dist_add_left] using hL.dist_le_mul x y
    have hm : LipschitzWith 1 (fun x => v - d x) := by
      refine lipschitzWith_iff_dist_le_mul.mpr fun x y => ?_
      simpa only [sub_eq_add_neg, dist_add_left, dist_neg_neg] using hL.dist_le_mul x y
    have h₁ := h _ hp.lipschitzOnWith
    have h₂ := h _ hm.lipschitzOnWith
    simp only [hd, add_zero, sub_zero, integral_add (continuous_const.intervalIntegrable _ _)
      (hL.continuous.intervalIntegrable _ _), integral_sub (continuous_const.intervalIntegrable _ _)
      (hL.continuous.intervalIntegrable _ _), integral_const, smul_eq_mul] at h₁ h₂
    change |(b-a)*v - A v| + (∫ x in a..b, d x) ≤ e
    rcases le_total (A v) ((b-a)*v) with hv | hv
    · rw [abs_of_nonneg (sub_nonneg.mpr hv)]; linarith [(abs_le.mp h₁).2]
    · rw [abs_of_nonpos (sub_nonpos.mpr hv)]; linarith [(abs_le.mp h₂).1]
  · intro h f hf
    have he : |(∫ x in a..b, f x) - (b-a) * f c| ≤ ∫ x in a..b, d x := by
      rw [← smul_eq_mul, ← intervalIntegral.integral_const, ← integral_sub
        (hf.continuousOn.intervalIntegrable_of_Icc hab) (continuous_const.intervalIntegrable _ _)]
      refine (abs_integral_le_integral_abs hab).trans (integral_mono_on hab
        ((hf.continuousOn.sub continuousOn_const).abs.intervalIntegrable_of_Icc hab)
        (hL.continuous.intervalIntegrable _ _) ?_)
      intro x hx
      simpa only [d, infDist_singleton, Real.dist_eq, NNReal.coe_one, one_mul] using
        hf.dist_le_mul x hx c hc
    calc
      _ ≤ |(∫ x in a..b, f x) - (b-a) * f c| + |(b-a) * f c - A (f c)| := by
        simpa only [Real.dist_eq] using dist_triangle (∫ x in a..b, f x) ((b-a)*f c) (A (f c))
      _ ≤ _ := by linarith [h (f c)]

end intervalIntegral
