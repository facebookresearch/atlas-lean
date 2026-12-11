/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import MathlibExt.Analysis.PDE.LaplaceMeanValue
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Harmonic functions are smooth

A locally integrable function with the ball mean value property equals, near each point, its
convolution with a smooth radial kernel. The kernel is $k(y)=\int_{|y|}^\infty w(s)\,ds$ for a
smooth bump $w$ supported in $(r/4,r/2)$. By Fubini, $\int u(x-y)k(y)\,dy$ is the integral in $s$
of $w(s)$ times the integral of $u$ over the ball of radius $s$ about $x$, which the mean value
property turns into $u(x)\int k$. The convolution of a locally integrable function with a smooth
compactly supported kernel is smooth.
-/

public section

open MeasureTheory Metric Set Filter Topology InnerProductSpace
open MathlibExt.Analysis.PDE.LaplaceMeanValueWanted
open scoped ContDiff Convolution
open Laplacian

namespace HarmonicSmooth

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Layer-cake identity: integrating against the radial kernel `∫_{|y|}^∞ w` averages over balls. -/
private theorem integral_mul_kernel {F : E → ℝ} {x : E} {r : ℝ}
    (hF : IntegrableOn F (closedBall x r))
    (hmv : ∀ s, 0 < s → s ≤ r →
      ∫ y in closedBall x s, F y = volume.real (closedBall (0 : E) s) * F x)
    {w : ℝ → ℝ} (hw : Continuous w) (hws : ∀ s, w s ≠ 0 → 0 < s ∧ s ≤ r) :
    ∫ y, F (x - y) * ∫ s in Ici ‖y‖, w s =
      F x * ∫ s, w s * volume.real (closedBall (0 : E) s) := by
  -- the kernel vanishes outside the ball of radius `r`
  have hk0 : ∀ y : E, r < ‖y‖ → ∫ s in Ici ‖y‖, w s = 0 := fun y hy ↦
    setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
      by_contra h; have := (hws s h).2; have : ‖y‖ ≤ s := hs; linarith
  set G : E → ℝ := fun y ↦ (closedBall x r).indicator F (x - y)
  have hG : Integrable G := by
    have : Integrable ((closedBall x r).indicator F) :=
      (integrable_indicator_iff measurableSet_closedBall).mpr hF
    exact this.comp_sub_left x
  have hwi : Integrable w := by
    refine hw.integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_Icc (a := 0)
      (b := r)) fun s hs ↦ ?_)
    by_contra h; exact hs ⟨(hws s h).1.le, (hws s h).2⟩
  have hGF : ∀ y : E, F (x - y) * ∫ s in Ici ‖y‖, w s = G y * ∫ s in Ici ‖y‖, w s := by
    intro y
    by_cases hy : ‖y‖ ≤ r
    · have : x - y ∈ closedBall x r := by simpa [dist_eq_norm] using hy
      simp [G, indicator_of_mem this]
    · rw [hk0 y (not_le.mp hy), mul_zero, mul_zero]
  simp_rw [hGF]
  -- Fubini
  set g : E → ℝ → ℝ := fun y s ↦ G y * (Ici ‖y‖).indicator w s
  have hmeas : AEStronglyMeasurable (Function.uncurry g) (volume.prod volume) := by
    refine (hG.aestronglyMeasurable.comp_fst (ν := volume)).mul ?_
    have hset : MeasurableSet {p : E × ℝ | ‖p.1‖ ≤ p.2} :=
      measurableSet_le (continuous_norm.comp continuous_fst).measurable continuous_snd.measurable
    have : (fun p : E × ℝ ↦ (Ici ‖p.1‖).indicator w p.2) =
        {p : E × ℝ | ‖p.1‖ ≤ p.2}.indicator (fun p ↦ w p.2) := by
      ext p; simp [indicator, mem_Ici]
    rw [this]
    exact ((hw.measurable.comp measurable_snd).indicator hset).aestronglyMeasurable
  have hint : Integrable (Function.uncurry g) (volume.prod volume) := by
    refine Integrable.mono' (hG.norm.mul_prod hwi.norm) hmeas (ae_of_all _ fun p ↦ ?_)
    simp only [Function.uncurry, g, norm_mul]
    gcongr
    simp only [indicator]
    split_ifs <;> simp
  have hswap := integral_integral_swap hint
  have hin : ∀ y : E, ∫ s in Ici ‖y‖, w s = ∫ s, (Ici ‖y‖).indicator w s := fun y ↦
    (integral_indicator measurableSet_Ici).symm
  simp_rw [hin, ← integral_const_mul]
  change ∫ y, ∫ s, g y s = _
  rw [hswap]
  congr 1
  ext s
  -- the inner integral is an integral over a ball
  by_cases hs : w s = 0
  · simp [g, hs, indicator]
  obtain ⟨hs0, hsr⟩ := hws s hs
  have h1 : ∀ y : E, g y s = w s * (closedBall x s).indicator F (x - y) := by
    intro y
    simp only [g, G, indicator, mem_Ici, mem_closedBall, dist_eq_norm, sub_sub_cancel_left,
      norm_neg]
    by_cases hy : ‖y‖ ≤ s
    · simp [hy, hy.trans hsr, mul_comm]
    · simp [hy]
  simp_rw [h1, integral_const_mul]
  rw [integral_sub_left_eq_self (fun z ↦ (closedBall x s).indicator F z) volume x,
    integral_indicator measurableSet_closedBall, hmv s hs0 hsr]
  ring

/-- A smooth radial kernel `y ↦ ∫_{|y|}^∞ w` with `w` a smooth bump supported in `(r/4, r/2)`. -/
private theorem exists_kernel {r : ℝ} (hr : 0 < r) :
    ∃ w : ℝ → ℝ, Continuous w ∧ (∀ s, w s ≠ 0 → 0 < s ∧ s ≤ r) ∧
      ContDiff ℝ ∞ (fun y : E ↦ ∫ s in Ici ‖y‖, w s) ∧
      HasCompactSupport (fun y : E ↦ ∫ s in Ici ‖y‖, w s) ∧
      0 < ∫ y : E, ∫ s in Ici ‖y‖, w s := by
  let f : ContDiffBump (3 * r / 8 : ℝ) := ⟨r / 16, r / 8, by positivity, by linarith⟩
  set w : ℝ → ℝ := ⇑f
  have hw : Continuous w := f.continuous
  have hsupp : ∀ s, w s ≠ 0 → r / 4 < s ∧ s < r / 2 := by
    intro s hs
    have : s ∈ ball (3 * r / 8) (r / 8) := f.support_eq ▸ hs
    rw [Real.ball_eq_Ioo] at this
    constructor <;> linarith [this.1, this.2]
  have hws : ∀ s, w s ≠ 0 → 0 < s ∧ s ≤ r := fun s hs ↦
    ⟨by linarith [(hsupp s hs).1], by linarith [(hsupp s hs).2]⟩
  have hwi : Integrable w := f.integrable
  have hw0 : 0 ≤ w := fun s ↦ f.nonneg
  -- the profile `W t = ∫_{[t,∞)} w = C - ∫_0^t w`
  set P : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, w s
  have hW : ∀ t, ∫ s in Ici t, w s = (∫ s, w s) - P t := by
    intro t
    have h1 := integral_add_compl (measurableSet_Iic (a := t)) hwi
    rw [compl_Iic] at h1
    have h2 := intervalIntegral.integral_Iic_sub_Iic (μ := volume) (f := w) (a := 0) (b := t)
      hwi.integrableOn hwi.integrableOn
    have h3 : ∫ s in Iic (0 : ℝ), w s = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
        by_contra h; have := (hsupp s h).1; have : s ≤ 0 := hs; linarith
    rw [integral_Ici_eq_integral_Ioi]
    simp only [P]
    linarith
  have hP : ContDiff ℝ ∞ P := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun t ↦ (hw.integral_hasStrictDerivAt 0 t).hasDerivAt.differentiableAt, ?_⟩
    have : deriv P = w := funext fun t ↦ hw.deriv_integral w 0 t
    rw [this]
    exact f.contDiff
  have hP0 : ∀ t, |t| < r / 4 → P t = 0 := by
    intro t ht
    simp only [P]
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ ?_]
    · simp
    · by_contra h
      have h1 := (hsupp s h).1
      rcases le_total 0 t with h0 | h0
      · rw [uIcc_of_le h0] at hs; rw [abs_of_nonneg h0] at ht; linarith [hs.2]
      · rw [uIcc_of_ge h0] at hs; linarith [hs.2]
  set k : E → ℝ := fun y ↦ ∫ s in Ici ‖y‖, w s
  have hk : k = fun y ↦ (∫ s, w s) - P ‖y‖ := funext fun y ↦ hW ‖y‖
  have hkC : ContDiff ℝ ∞ k := by
    rw [hk, contDiff_iff_contDiffAt]
    intro y
    rcases eq_or_ne y 0 with rfl | hy
    · refine contDiffAt_const (c := ∫ s, w s).congr_of_eventuallyEq ?_
      filter_upwards [ball_mem_nhds (0 : E) (show 0 < r / 4 by positivity)] with z hz
      rw [mem_ball_zero_iff] at hz
      simp [hP0 ‖z‖ (by rwa [abs_norm])]
    · exact (contDiff_const.sub hP).contDiffAt.comp y (contDiffAt_norm ℝ hy)
  have hks : HasCompactSupport k := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : E) r) fun y hy ↦ ?_
    rw [mem_closedBall_zero_iff, not_le] at hy
    exact setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
      by_contra h; have := (hws s h).2; have : ‖y‖ ≤ s := hs; linarith
  refine ⟨w, hw, hws, hkC, hks, ?_⟩
  have hc : f (3 * r / 8) = 1 := f.one_of_mem_closedBall (mem_closedBall_self (by positivity))
  have hC : 0 < ∫ s, w s :=
    integral_pos_of_integrable_nonneg_ne_zero hw hwi hw0 (x := 3 * r / 8) (by simp [w, hc])
  have hk0 : k 0 ≠ 0 := by
    rw [hk]; simp only [norm_zero]
    rw [hP0 0 (by rw [abs_zero]; positivity), sub_zero]; exact hC.ne'
  exact integral_pos_of_integrable_nonneg_ne_zero hkC.continuous
    (hkC.continuous.integrable_of_hasCompactSupport hks)
    (fun y ↦ setIntegral_nonneg measurableSet_Ici fun s _ ↦ hw0 s) hk0

/-- **Locally integrable functions with the ball mean value property are smooth.** Let
$U\subseteq E$ be open in a finite-dimensional real inner product space and let $u:U\to\mathbb R$
be locally integrable. Suppose $u(x)$ equals the average of $u$ over $\overline B(x,r)$ whenever
$r>0$ and $\overline B(x,r)\subseteq U$. Then $u$ is $C^\infty$ on $U$.

Source: Richard F. Bass, *Real Analysis for Graduate Students*, version 5.0, Theorem 22.4,
p. 328, for bounded $u$ on a domain in $\mathbb R^n$, https://bass.math.uconn.edu/. The
locally integrable form and the proof by convolution with a smooth radial kernel are derived
here. -/
theorem contDiffOn_of_forall_average_closedBall {U : Set E} (hU : IsOpen U) {u : E → ℝ}
    (hu : LocallyIntegrableOn u U (volume : Measure E))
    (hmv : ∀ x : E, ∀ r : ℝ, 0 < r → closedBall x r ⊆ U → ⨍ y in closedBall x r, u y = u x) :
    ContDiffOn ℝ ∞ u U := by
  intro x₀ hx₀
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  set r := ε / 4
  have hr : 0 < r := by positivity
  have hsub : closedBall x₀ (2 * r) ⊆ U :=
    (closedBall_subset_ball (by simp only [r]; linarith)).trans hball
  obtain ⟨w, hw, hws, hkC, hks, hK⟩ := exists_kernel (E := E) hr
  set k : E → ℝ := fun y ↦ ∫ s in Ici ‖y‖, w s
  set v : E → ℝ := (closedBall x₀ (2 * r)).indicator u
  have hv : Integrable v := (integrable_indicator_iff measurableSet_closedBall).mpr
    (hu.integrableOn_compact_subset hsub (isCompact_closedBall _ _))
  set K := ∫ y, k y
  have hconv : ContDiff ℝ ∞ (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v) :=
    hks.contDiff_convolution_left (L := ContinuousLinearMap.lsmul ℝ ℝ) hkC hv.locallyIntegrable
  have hvol (s : ℝ) (hs : 0 < s) : volume.real (closedBall (0 : E) s) ≠ 0 :=
    (ENNReal.toReal_pos (measure_closedBall_pos volume 0 hs).ne' measure_closedBall_lt_top.ne).ne'
  have heq : ∀ x ∈ ball x₀ r, u x = K⁻¹ * (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v) x := by
    intro x hx
    have hxr : dist x x₀ < r := hx
    have hxin : x ∈ closedBall x₀ (2 * r) := by
      rw [mem_closedBall]; linarith
    have hvx : v x = u x := indicator_of_mem hxin u
    have hmvx : ∀ s, 0 < s → s ≤ r →
        ∫ y in closedBall x s, v y = volume.real (closedBall (0 : E) s) * v x := by
      intro s hs hsr
      have hsub' : closedBall x s ⊆ closedBall x₀ (2 * r) :=
        closedBall_subset_closedBall' (by linarith)
      rw [setIntegral_indicator measurableSet_closedBall, inter_eq_left.mpr hsub', hvx]
      have h := hmv x s hs (hsub'.trans hsub)
      rw [setAverage_eq, smul_eq_mul, Measure.addHaar_real_closedBall_center] at h
      rw [← h, ← mul_assoc, mul_inv_cancel₀ (hvol s hs), one_mul]
    have hmain := integral_mul_kernel (F := v) (x := x) hv.integrableOn hmvx hw hws
    have hone := integral_mul_kernel (F := fun _ ↦ (1 : ℝ)) (x := x) (r := r)
      (continuousOn_const.integrableOn_compact (isCompact_closedBall _ _))
      (fun s _ _ ↦ by
        rw [setIntegral_const, smul_eq_mul, mul_one, mul_one,
          Measure.addHaar_real_closedBall_center]) hw hws
    simp only [one_mul] at hone
    have hc : (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v) x = v x * K := by
      rw [convolution_def]
      simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      simp_rw [mul_comm (k _)]
      change ∫ t, v (x - t) * ∫ s in Ici ‖t‖, w s = _
      rw [hmain, ← hone]
    rw [hc, hvx, mul_comm (u x), ← mul_assoc, inv_mul_cancel₀ hK.ne', one_mul]
  have hat : ContDiffAt ℝ ∞ u x₀ :=
    (contDiff_const.mul hconv).contDiffAt.congr_of_eventuallyEq
      (by filter_upwards [ball_mem_nhds x₀ hr] with x hx using heq x hx)
  exact hat.contDiffWithinAt

/-- **Harmonic functions on an open set are smooth.** If $u$ is harmonic on a neighbourhood of
each point of an open set $U$ in a finite-dimensional real inner product space, then $u$ is
$C^\infty$ on $U$.

Source: Richard F. Bass, *Real Analysis for Graduate Students*, version 5.0, §22.4, p. 328, the
remark after Theorem 22.4, https://bass.math.uconn.edu/. The proof is derived here. -/
theorem contDiffOn_of_harmonicOnNhd {U : Set E} (hU : IsOpen U) {u : E → ℝ}
    (hu : HarmonicOnNhd u U) : ContDiffOn ℝ ∞ u U :=
  contDiffOn_of_forall_average_closedBall hU
    (hu.continuousOn.locallyIntegrableOn hU.measurableSet)
    ((harmonicOnNhd_iff_forall_average_closedBall hU hu.contDiffOn).mp hu)

/-- **Harmonic functions are smooth.** Let $\Omega\subseteq\mathbb R^n$ be open and let
$u\in C^2(\Omega)$ satisfy $\Delta u=0$ on $\Omega$. Then $u\in C^\infty(\Omega)$.

Source: Richard F. Bass, *Real Analysis for Graduate Students*, version 5.0, §22.4, p. 328, the
remark after Theorem 22.4, https://bass.math.uconn.edu/. The proof is derived here. -/
theorem contDiffOn_of_laplacian_eq_zero {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffOn ℝ 2 u Ω)
    (hΔ : ∀ x ∈ Ω, Δ u x = 0) : ContDiffOn ℝ ∞ u Ω :=
  contDiffOn_of_harmonicOnNhd hΩ fun x hx ↦
    ⟨hu.contDiffAt (hΩ.mem_nhds hx), by
      filter_upwards [hΩ.mem_nhds hx] with y hy using hΔ y hy⟩

end HarmonicSmooth
