/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith

/-!
# Optimal recovery of integrals from noisy Lipschitz samples

With point samples on a nonempty set, mean distance to that set determines the uncertainty
in a probability integral. The lower bound uses two functions compatible with exactly the
same observed data. The upper bound works without choosing a measurable nearest sample.
-/

public section

open Set Filter Metric MeasureTheory
open scoped Topology NNReal

namespace MathlibExt.SampledIntegration

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

private lemma integrable_lip {μ : Measure X} [IsProbabilityMeasure μ] {a : X}
    (ha : Integrable (fun x ↦ dist x a) μ) {K : ℝ≥0} {f : X → ℝ} (hf : LipschitzWith K f) :
    Integrable f μ := by
  have hi := (integrable_const (μ := μ) |f a|).add (ha.const_mul (K : ℝ))
  apply hi.mono' hf.continuous.aestronglyMeasurable
  refine .of_forall fun x ↦ ?_
  have h := hf.dist_le_mul x a
  rw [Real.dist_eq] at h
  have hs := abs_sub_le (f x) (f a) 0
  simp only [sub_zero] at hs; change |f x| ≤ |f a| + K * dist x a; linarith

/-- **Mean distance to the sampling set gives the exact minimax error of integration.**
Let $\mu$ be a probability measure on a metric space with measurable open sets and finite
first moment about some point. An estimator receives one real number at each point of a
nonempty set $S$, within $\delta\ge0$ of the true value of an unknown real $K$-Lipschitz
function. Over all estimators, the least worst-case absolute error for its integral is
$\delta+K\int d(x,S)\,d\mu(x)$.

Source: proved here. Related: Jiří Lebl, *Basic Analysis I*, v6.3, §6.1, Exercise 6.1.11,
p. 233, https://www.jirka.org/ra/, compares centered integral averages with point values on
an interval. The optimal recovery problem from noisy values is a separate result. -/
theorem isLeast_sampled_integral_error (μ : Measure X) [IsProbabilityMeasure μ] {a : X}
    (ha : Integrable (fun x ↦ dist x a) μ) {S : Set X} (hS : S.Nonempty) (K : ℝ≥0)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    IsLeast {e : ℝ | ∃ R : (S → ℝ) → ℝ, ∀ (f : X → ℝ) (y : S → ℝ), LipschitzWith K f →
      (∀ s : S, |f s - y s| ≤ δ) → |(∫ x, f x ∂μ) - R y| ≤ e}
      (δ + K * ∫ x, infDist x S ∂μ) := by
  classical
  let d (x : X) := δ + K * infDist x S
  have lip : LipschitzWith K d := by
    apply LipschitzWith.of_le_add_mul K; intro x y
    have h := infDist_le_infDist_add_dist (s := S) (x := x) (y := y)
    dsimp [d]; nlinarith [mul_le_mul_of_nonneg_left h K.coe_nonneg]
  have hi := integrable_lip ha (lipschitz_infDist_pt S)
  have hd := integrable_lip ha lip
  have val : (∫ x, d x ∂μ) = δ + K * ∫ x, infDist x S ∂μ := by
    dsimp [d]; rw [integral_add (integrable_const _) (hi.const_mul _), integral_const_mul]; simp
  rw [← val]
  let P (y : S → ℝ) : Set ℝ := {s | ∃ f : X → ℝ, LipschitzWith K f ∧
    (∀ z : S, |f z - y z| ≤ δ) ∧ (∫ x, f x ∂μ) = s}
  have diam {y : S → ℝ} {p q : ℝ} (hp : p ∈ P y) (hq : q ∈ P y) : p ≤ q + 2 * ∫ x, d x ∂μ := by
    obtain ⟨f, hf, hfy, rfl⟩ := hp
    obtain ⟨g, hg, hgy, rfl⟩ := hq
    have local_le (x : X) : f x - g x ≤ 2 * d x := by
      have approx (r : ℝ) (hr : infDist x S < r) : f x - g x ≤ 2 * (δ + K * r) := by
        obtain ⟨z, hz, he⟩ := (infDist_lt_iff hS).mp hr
        have h₁ := hf.le_add_mul x z
        have h₂ := hg.le_add_mul z x
        rw [dist_comm z x] at h₂
        have h₃ := (abs_le.mp (hfy ⟨z, hz⟩)).2
        have h₄ := (abs_le.mp (hgy ⟨z, hz⟩)).1
        dsimp only at h₃ h₄
        linarith [mul_le_mul_of_nonneg_left he.le K.coe_nonneg]
      apply ge_of_tendsto (f := fun r ↦ 2 * (δ + K * r)) (x := 𝓝[>] (infDist x S))
        (by apply ContinuousWithinAt.tendsto; fun_prop)
      exact mem_of_superset (self_mem_nhdsWithin (s := Ioi (infDist x S))) (fun r hr ↦ approx r hr)
    have h := integral_mono ((integrable_lip ha hf).sub (integrable_lip ha hg))
      (hd.const_mul 2) local_le
    simp only [Pi.sub_apply] at h
    rw [integral_sub (integrable_lip ha hf) (integrable_lip ha hg), integral_const_mul] at h
    linarith
  constructor
  · refine ⟨fun y ↦ sSup (P y) - ∫ x, d x ∂μ, fun f y hf hy ↦ ?_⟩
    have hp : (∫ x, f x ∂μ) ∈ P y := ⟨f, hf, hy, rfl⟩
    have hbound : ∀ p ∈ P y, p ≤ (∫ x, f x ∂μ) + 2 * ∫ x, d x ∂μ := fun _ h ↦ diam h hp
    have hl := le_csSup (show BddAbove (P y) from ⟨_, hbound⟩) hp
    have hu := csSup_le ⟨_, hp⟩ hbound
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rintro e ⟨R, hR⟩
    have h₁ := hR d 0 lip (fun z ↦ by simp [d, infDist_zero_of_mem z.property, abs_of_nonneg hδ])
    have h₂ := hR (-d) 0 lip.neg (fun z ↦ by
      simp [d, infDist_zero_of_mem z.property, abs_of_nonneg hδ])
    change |(∫ x, -d x ∂μ) - R 0| ≤ e at h₂
    rw [integral_neg] at h₂
    linarith [(abs_le.mp h₁).2, (abs_le.mp h₂).1]

private lemma avg_dist (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) :
    (∫ t in (0 : ℝ)..1, dist t c) = (c - 1/2) ^ 2 + 1/4 := by
  have cont : Continuous (fun t ↦ dist t c) := continuous_id.dist continuous_const
  rw [← intervalIntegral.integral_add_adjacent_intervals (cont.intervalIntegrable 0 c)
    (cont.intervalIntegrable c 1)]
  have left : (∫ t in (0 : ℝ)..c, dist t c) = ∫ t in (0 : ℝ)..c, c - t := by
    apply intervalIntegral.integral_congr; rw [uIcc_of_le hc.1]; intro t ht
    change dist t c = c - t
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub]
  have right : (∫ t in c..1, dist t c) = ∫ t in c..1, t - c := by
    apply intervalIntegral.integral_congr; rw [uIcc_of_le hc.2]; intro t ht
    change dist t c = t - c
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
  have idint (a b : ℝ) : IntervalIntegrable (fun t : ℝ ↦ t) volume a b :=
    continuous_id.intervalIntegrable _ _
  rw [left, right, intervalIntegral.integral_sub (f := fun _ ↦ c) intervalIntegrable_const
    (idint 0 c), intervalIntegral.integral_sub (g := fun _ ↦ c) (idint c 1)
    intervalIntegrable_const, integral_id, integral_id, intervalIntegral.integral_const,
    intervalIntegral.integral_const]
  simp only [smul_eq_mul]; ring

/-- **The error of reporting one noisy observation is bounded by its site and noise level.**
For a real $K$-Lipschitz function on $[0,1]$, let $y$ differ from the value at $c\in[0,1]$
by at most $\delta$. Then $y$ estimates the integral with absolute error at most
$\delta+K((c-1/2)^2+1/4)$.

Source: proved here. Compare Jiří Lebl, *Basic Analysis I*, v6.3, §6.1, Exercise 6.1.11,
p. 233, https://www.jirka.org/ra/, on approximating a point value by centered averages. -/
theorem error_of_single_observation {K : ℝ≥0} {f : ℝ → ℝ} (hf : LipschitzOnWith K f (Icc 0 1))
    {δ c y : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (hy : |f c - y| ≤ δ) :
    |(∫ x in (0 : ℝ)..1, f x) - y| ≤ δ + K * ((c - 1/2) ^ 2 + 1/4) := by
  have hi := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) zero_le_one hf.continuousOn
  have hdist : Continuous (fun x : ℝ ↦ dist x c) := continuous_id.dist continuous_const
  have hm : Continuous (fun x : ℝ ↦ δ + K * dist x c) := by fun_prop
  have hsub : (∫ x in (0 : ℝ)..1, f x) - y = ∫ x in (0 : ℝ)..1, f x - y := by
    rw [intervalIntegral.integral_sub hi intervalIntegrable_const, intervalIntegral.integral_const]
    simp
  rw [hsub]
  refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
  calc
    _ ≤ ∫ x in (0 : ℝ)..1, δ + K * dist x c := by
      have hc' : ContinuousOn (fun x ↦ |f x - y|) (Icc 0 1) :=
        (hf.continuousOn.sub continuousOn_const).abs
      apply intervalIntegral.integral_mono_on zero_le_one
        (ContinuousOn.intervalIntegrable_of_Icc (μ := volume) zero_le_one hc')
        (hm.intervalIntegrable _ _)
      intro x hx
      have h := hf.dist_le_mul x hx c hc
      rw [Real.dist_eq (f x)] at h
      linarith [abs_sub_le (f x) (f c) y]
    _ = _ := by
      rw [intervalIntegral.integral_add (f := fun _ ↦ δ) intervalIntegrable_const
        ((hdist.const_mul (K : ℝ)).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, avg_dist c hc]; simp

/-- **One noisy sample has a sharp quadratic integration-error profile on the unit interval.**
An estimator of the integral of a real $K$-Lipschitz function on $[0,1]$ receives a single
number within $\delta\ge0$ of $f(c)$, where $0\le c\le1$. The least uniform absolute error,
over arbitrary estimators, equals $\delta+K((c-1/2)^2+1/4)$.

Source: proved here. Compare Jiří Lebl, *Basic Analysis I*, v6.3, §6.1, Exercise 6.1.11,
p. 233, https://www.jirka.org/ra/. The exercise asks for convergence of centered averages,
not a sharp estimate from one observation. -/
theorem isLeast_single_sample (K : ℝ≥0) {δ c : ℝ} (hδ : 0 ≤ δ) (hc : c ∈ Icc (0 : ℝ) 1) :
    IsLeast {e : ℝ | ∃ R : ℝ → ℝ, ∀ (f : ℝ → ℝ) (y : ℝ), LipschitzOnWith K f (Icc 0 1) →
      |f c - y| ≤ δ → |(∫ x in (0 : ℝ)..1, f x) - R y| ≤ e}
      (δ + K * ((c - 1/2) ^ 2 + 1/4)) := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 1)
  let : IsProbabilityMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  have hi : Integrable (fun t : ℝ ↦ dist t c) μ :=
    ((continuous_id.dist continuous_const).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have H := isLeast_sampled_integral_error μ hi (singleton_nonempty c) K hδ
  have e : (∫ t, infDist t {c} ∂μ) = (c - 1/2) ^ 2 + 1/4 := by
    simpa only [infDist_singleton, intervalIntegral.integral_of_le zero_le_one] using avg_dist c hc
  rw [e] at H
  refine ⟨?_, ?_⟩
  · exact ⟨id, fun _ _ hf hy ↦ error_of_single_observation hf hc hy⟩
  · rintro r ⟨R, h⟩
    refine H.2 ⟨fun y ↦ R (y ⟨c, mem_singleton c⟩), fun f y hf hy ↦ ?_⟩
    simpa only [intervalIntegral.integral_of_le zero_le_one] using
      h f _ hf.lipschitzOnWith (hy ⟨c, mem_singleton c⟩)

/-- **Only a midpoint sample can achieve the optimal single-observation error.**
For real functions on $[0,1]$ with Lipschitz bound $K>0$ and measurement error at most
$\delta\ge0$, some estimator based only on the observation at $c\in[0,1]$ guarantees an
absolute integration error of at most $\delta+K/4$ if and only if $c=1/2$.

Source: proved here. Related: Jiří Lebl, *Basic Analysis I*, v6.3, §6.1, Exercise 6.1.11,
p. 233, https://www.jirka.org/ra/, uses centered averages. The uniqueness of the optimal
sampling site is not part of that exercise. -/
theorem achieves_midpoint_error_iff {K : ℝ≥0} (hK : 0 < K) {δ c : ℝ} (hδ : 0 ≤ δ)
    (hc : c ∈ Icc (0 : ℝ) 1) :
    (∃ R : ℝ → ℝ, ∀ (f : ℝ → ℝ) (y : ℝ), LipschitzOnWith K f (Icc 0 1) →
      |f c - y| ≤ δ → |(∫ x in (0 : ℝ)..1, f x) - R y| ≤ δ + K / 4) ↔ c = 1/2 := by
  have H := isLeast_single_sample K hδ hc
  constructor
  · intro h
    have e := H.2 h
    by_contra ne
    have hp := mul_pos (show (0 : ℝ) < K from hK) (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))
    change δ + K * ((c - 1/2) ^ 2 + 1/4) ≤ δ + K / 4 at e
    linarith [show (K : ℝ) * ((c - 1/2) ^ 2 + 1/4) = K * (c - 1/2) ^ 2 + K / 4 by ring]
  · rintro rfl
    simpa only [mem_ofPred_eq, sub_self, zero_pow (by decide : 2 ≠ 0), zero_add, mul_one_div]
      using H.1

end MathlibExt.SampledIntegration
