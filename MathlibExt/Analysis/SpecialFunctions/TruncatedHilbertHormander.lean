/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Hörmander's condition for the truncated Hilbert kernels

Let $H_{\varepsilon N}(x)=\frac1{\pi x}$ for $\varepsilon<|x|<N$ and $0$ otherwise. For
$|x|\ge2|y|$ we have $\frac{|x|}2\le|x-y|\le\frac{3|x|}2$, so:
* if $x$ and $x-y$ both lie in the shell, $|H_{\varepsilon N}(x-y)-H_{\varepsilon N}(x)|=
  \frac{|y|}{\pi|x||x-y|}\le\frac{2|y|}{\pi x^2}$, the bound Bass gives for the untruncated
  kernel on p. 360;
* if exactly one of them does, the difference is at most $\frac2{\pi|x|}$ and $|x|$ lies in
  $[\frac{2\varepsilon}3,2\varepsilon]$ or in $[\frac{2N}3,2N]$.
The first bound integrates to at most $2$ over $|x|\ge2|y|$, and each shell term to
$\frac4\pi\log3$, whatever $\varepsilon$, $N$ and $y$ are.
-/

public section

open MeasureTheory Set Real

namespace TruncatedHilbertHormander

/-- **The truncated Hilbert kernel.** `truncatedHilbertKernel ε N x` is $\frac1{\pi x}$ when
$\varepsilon<|x|<N$ and $0$ otherwise.

Source: Richard F. Bass, *Real Analysis for Graduate Students*, version 5.0, display (24.8),
p. 358, https://bass.math.uconn.edu/. -/
@[expose] noncomputable def truncatedHilbertKernel (ε N x : ℝ) : ℝ :=
  {x : ℝ | ε < |x| ∧ |x| < N}.indicator (fun x ↦ (π * x)⁻¹) x

/-- The shell majorant `x ↦ 2 / (π |x|)` on `α ≤ |x| ≤ 3α`. -/
private noncomputable def shell (α x : ℝ) : ℝ := (Icc α (3 * α)).indicator (fun t ↦ 2 / (π * t)) |x|

private theorem shell_nonneg (α x : ℝ) : 0 ≤ shell α x := by
  unfold shell
  by_cases h : |x| ∈ Icc α (3 * α)
  · rw [indicator_of_mem h]; positivity
  · rw [indicator_of_notMem h]

private theorem integrable_shell {α : ℝ} (hα : 0 < α) : Integrable (shell α) := by
  have hm : Measurable (shell α) := by
    unfold shell
    exact (Measurable.indicator (by fun_prop) measurableSet_Icc).comp continuous_abs.measurable
  refine Integrable.mono' ((integrableOn_const (C := 2 / (π * α))
    (measure_closedBall_lt_top (x := (0 : ℝ)) (r := 3 * α)).ne).integrable_indicator
    Metric.isClosed_closedBall.measurableSet) hm.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (shell_nonneg α x)]
  unfold shell
  by_cases h : |x| ∈ Icc α (3 * α)
  · rw [indicator_of_mem h, indicator_of_mem (show x ∈ Metric.closedBall (0 : ℝ) (3 * α) by
      simpa [Real.dist_eq] using h.2)]
    gcongr
    exact h.1
  · rw [indicator_of_notMem h]
    exact indicator_nonneg (fun _ _ ↦ by positivity) _

private theorem integral_shell {α : ℝ} (hα : 0 < α) : ∫ x, shell α x = 4 / π * log 3 := by
  unfold shell
  rw [integral_comp_abs (f := fun t ↦ (Icc α (3 * α)).indicator (fun t ↦ 2 / (π * t)) t),
    setIntegral_indicator measurableSet_Icc,
    show Ioi (0 : ℝ) ∩ Icc α (3 * α) = Icc α (3 * α) from
      inter_eq_right.mpr fun t ht ↦ lt_of_lt_of_le hα ht.1,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  have : ∫ t in α..3 * α, 2 / (π * t) = 2 / π * ∫ t in α..3 * α, t⁻¹ := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; ext t; field_simp
  rw [this, integral_inv_of_pos hα (by linarith), show 3 * α / α = 3 by field_simp]
  ring

/-- **Hörmander's condition for the truncated Hilbert kernels, uniformly.** For all
$0<\varepsilon$, $0<N$ and $y\in\mathbb R$, the function
$x\mapsto|H_{\varepsilon N}(x-y)-H_{\varepsilon N}(x)|$ is integrable on $\{|x|\ge2|y|\}$ and its
integral there is at most $8$.

Source: posed as an exercise in Richard F. Bass, *Real Analysis for Graduate Students*, version
5.0, Exercise 24.8, p. 367, https://bass.math.uconn.edu/, for $\varepsilon\in(0,1)$ and
$N\in(8,\infty)$, with Hörmander's condition as defined on p. 360. When $x$ and $x-y$ both lie
in the shell, the bound $\frac{2|y|}{\pi|x|^2}$ is the one Bass gives on p. 360 for the kernel
$\frac1{\pi x}$. The estimates where $x$ or $x-y$ crosses a cutoff, the explicit constant $8$,
the integrability and the broader parameter range are derived here. -/
theorem hormander_truncatedHilbertKernel {ε N : ℝ} (hε : 0 < ε) (hN : 0 < N) (y : ℝ) :
    IntegrableOn (fun x ↦ |truncatedHilbertKernel ε N (x - y) - truncatedHilbertKernel ε N x|)
        {x : ℝ | 2 * |y| ≤ |x|} ∧
      ∫ x in {x : ℝ | 2 * |y| ≤ |x|},
        |truncatedHilbertKernel ε N (x - y) - truncatedHilbertKernel ε N x| ≤ 8 := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp only [sub_zero, sub_self, abs_zero, integral_zero]
    exact ⟨integrableOn_zero, by norm_num⟩
  set a := 2 * |y|
  have ha : 0 < a := by positivity
  set G : ℝ → ℝ := fun x ↦ 2 / (π * a) * (1 + (x / a) ^ 2)⁻¹ + shell (2 * ε / 3) x +
    shell (2 * N / 3) x
  have hG1 : Integrable fun x : ℝ ↦ 2 / (π * a) * (1 + (x / a) ^ 2)⁻¹ :=
    (integrable_inv_one_add_sq.comp_div ha.ne').const_mul _
  have hGi : Integrable G :=
    (hG1.add (integrable_shell (by positivity))).add (integrable_shell (by positivity))
  have hG0 : ∀ x, 0 ≤ G x := fun x ↦ by
    have := shell_nonneg (2 * ε / 3) x
    have := shell_nonneg (2 * N / 3) x
    simp only [G]; positivity
  -- the pointwise bound
  have hbound : ∀ x, a ≤ |x| →
      |truncatedHilbertKernel ε N (x - y) - truncatedHilbertKernel ε N x| ≤ G x := by
    intro x hx
    have hx0 : 0 < |x| := lt_of_lt_of_le ha hx
    have hya : |y| ≤ |x| / 2 := by simp only [a] at hx; linarith
    have hlow : |x| / 2 ≤ |x - y| := by have := abs_sub_abs_le_abs_sub x y; linarith
    have hup : |x - y| ≤ 3 * |x| / 2 := by have := abs_sub x y; linarith
    have hxy0 : 0 < |x - y| := by linarith
    have hx' : x ≠ 0 := abs_pos.mp hx0
    have hxy' : x - y ≠ 0 := abs_pos.mp hxy0
    have hs1 := shell_nonneg (2 * ε / 3) x
    have hs2 := shell_nonneg (2 * N / 3) x
    have hg1 : 0 ≤ 2 / (π * a) * (1 + (x / a) ^ 2)⁻¹ := by positivity
    -- the value of a shell majorant on its shell
    have hshell : ∀ α, |x| ∈ Icc α (3 * α) → shell α x = 2 / (π * |x|) := fun α h ↦ by
      unfold shell; rw [indicator_of_mem h]
    have hinv : (π * |x|)⁻¹ ≤ 2 / (π * |x|) := by
      rw [inv_eq_one_div]; gcongr; norm_num
    have hinv' : (π * |x - y|)⁻¹ ≤ 2 / (π * |x|) := by
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [pi_pos]
    -- one point in the shell and the other outside
    have hone : ∀ v : ℝ, v ≤ 2 / (π * |x|) →
        (ε < |x - y| ∧ |x - y| < N ↔ ¬ (ε < |x| ∧ |x| < N)) → v ≤ G x := by
      intro v hv hiff
      by_cases hA : ε < |x| ∧ |x| < N
      · have hB : ¬ (ε < |x - y| ∧ |x - y| < N) := fun h ↦ hiff.mp h hA
        rcases not_and_or.mp hB with h | h
        · have hm : |x| ∈ Icc (2 * ε / 3) (3 * (2 * ε / 3)) := ⟨by linarith [hA.1], by linarith⟩
          simp only [G]; rw [hshell _ hm]; linarith
        · have hm : |x| ∈ Icc (2 * N / 3) (3 * (2 * N / 3)) := ⟨by linarith, by linarith [hA.2]⟩
          simp only [G]; rw [hshell _ hm]; linarith
      · have hB := hiff.mpr hA
        rcases not_and_or.mp hA with h | h
        · have hm : |x| ∈ Icc (2 * ε / 3) (3 * (2 * ε / 3)) := ⟨by linarith [hB.1], by linarith⟩
          simp only [G]; rw [hshell _ hm]; linarith
        · have hm : |x| ∈ Icc (2 * N / 3) (3 * (2 * N / 3)) := ⟨by linarith, by linarith [hB.2]⟩
          simp only [G]; rw [hshell _ hm]; linarith
    unfold truncatedHilbertKernel
    by_cases h1 : x - y ∈ {x : ℝ | ε < |x| ∧ |x| < N} <;>
      by_cases h2 : x ∈ {x : ℝ | ε < |x| ∧ |x| < N}
    · -- both in the shell
      rw [indicator_of_mem h1, indicator_of_mem h2]
      have e : (π * (x - y))⁻¹ - (π * x)⁻¹ = y / (π * x * (x - y)) := by
        field_simp; ring
      rw [e, abs_div, abs_mul, abs_mul, abs_of_pos pi_pos]
      have hG1 : 2 / (π * a) * (1 + (x / a) ^ 2)⁻¹ = 2 * a / (π * (a ^ 2 + |x| ^ 2)) := by
        rw [sq_abs]; field_simp
      have : |y| / (π * |x| * |x - y|) ≤ 2 / (π * a) * (1 + (x / a) ^ 2)⁻¹ := by
        rw [hG1, div_le_div_iff₀ (by positivity) (by positivity)]
        have hxa : a ^ 2 ≤ |x| ^ 2 := by gcongr
        have k1 : a ^ 2 + |x| ^ 2 ≤ 2 * |x| * (2 * |x - y|) := by nlinarith
        have k2 := mul_le_mul_of_nonneg_left k1 (mul_nonneg (abs_nonneg y) pi_pos.le)
        simp only [a] at k2 ⊢
        nlinarith
      simp only [G]; linarith
    · -- only `x - y` in the shell
      rw [indicator_of_mem h1, indicator_of_notMem h2, sub_zero, abs_inv, abs_mul,
        abs_of_pos pi_pos]
      exact hone _ hinv' ⟨fun _ ↦ h2, fun _ ↦ h1⟩
    · -- only `x` in the shell
      rw [indicator_of_notMem h1, indicator_of_mem h2, zero_sub, abs_neg, abs_inv, abs_mul,
        abs_of_pos pi_pos]
      exact hone _ hinv ⟨fun h ↦ absurd h h1, fun h ↦ absurd h2 h⟩
    · rw [indicator_of_notMem h1, indicator_of_notMem h2, sub_zero, abs_zero]
      exact hG0 x
  -- measurability
  have hKm : Measurable (truncatedHilbertKernel ε N) := by
    unfold truncatedHilbertKernel
    refine Measurable.indicator (by fun_prop) ?_
    exact (measurableSet_lt measurable_const continuous_abs.measurable).inter
      (measurableSet_lt continuous_abs.measurable measurable_const)
  have hFm : Measurable fun x ↦
      |truncatedHilbertKernel ε N (x - y) - truncatedHilbertKernel ε N x| :=
    continuous_abs.measurable.comp ((hKm.comp (measurable_id.sub_const y)).sub hKm)
  have hS : MeasurableSet {x : ℝ | 2 * |y| ≤ |x|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  have hFi : IntegrableOn (fun x ↦
      |truncatedHilbertKernel ε N (x - y) - truncatedHilbertKernel ε N x|)
      {x : ℝ | 2 * |y| ≤ |x|} :=
    Integrable.mono' hGi.integrableOn hFm.aestronglyMeasurable
      (ae_restrict_of_forall_mem hS fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_abs]; exact hbound x hx)
  refine ⟨hFi, ?_⟩
  -- the integral of the majorant
  have hint1 : ∫ x, 2 / (π * a) * (1 + (x / a) ^ 2)⁻¹ = 2 := by
    rw [integral_const_mul, Measure.integral_comp_div (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) a,
      integral_univ_inv_one_add_sq, abs_of_pos ha, smul_eq_mul]
    field_simp
  have hintG : ∫ x, G x = 2 + 8 / π * log 3 := by
    simp only [G]
    rw [integral_add (f := fun x ↦ 2 / (π * a) * (1 + (x / a) ^ 2)⁻¹ + shell (2 * ε / 3) x)
      (hG1.add (integrable_shell (by positivity))) (integrable_shell (by positivity)),
      integral_add hG1 (integrable_shell (by positivity)), hint1,
      integral_shell (by positivity), integral_shell (by positivity)]
    ring
  have hlog : log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
  calc ∫ x in {x : ℝ | 2 * |y| ≤ |x|},
        |truncatedHilbertKernel ε N (x - y) - truncatedHilbertKernel ε N x|
      ≤ ∫ x in {x : ℝ | 2 * |y| ≤ |x|}, G x :=
        setIntegral_mono_on hFi hGi.integrableOn hS hbound
    _ ≤ ∫ x, G x := setIntegral_le_integral hGi (ae_of_all _ hG0)
    _ = 2 + 8 / π * log 3 := hintG
    _ ≤ 8 := by
        have hπ : 3 < π := pi_gt_three
        have : 8 / π * log 3 ≤ 8 / 3 * 2 := by
          gcongr
        linarith

end TruncatedHilbertHormander
