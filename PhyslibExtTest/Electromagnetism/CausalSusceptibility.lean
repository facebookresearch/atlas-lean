/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.Electromagnetism.CausalSusceptibility
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tests for causal susceptibility

The causal exponential kernel belongs to `L¹ ∩ L²`. Its transform is evaluated
independently at nonzero boundary and interior frequencies, checking frequency sign and damping.
The upper-half-plane theorem also supplies regularity, energy, decay and crossing corollaries.
-/

open MeasureTheory
open scoped ENNReal

namespace MathlibExtTest.Physics.CausalSusceptibility

private noncomputable def kernel : ℝ → ℝ :=
  (Set.Ioi 0).indicator (fun t : ℝ => Real.exp (-t))

private theorem kernel_causal (t : ℝ) (ht : t < 0) : kernel t = 0 := by
  have hn : t ∉ Set.Ioi (0 : ℝ) := not_lt.mpr ht.le
  exact Set.indicator_of_notMem hn _

private theorem kernel_L1 : MemLp kernel 1 volume := by
  apply memLp_one_iff_integrable.mpr
  exact (integrableOn_exp_neg_Ioi 0).integrable_indicator measurableSet_Ioi

private theorem kernel_sq : (fun t : ℝ => kernel t ^ 2) =
    (Set.Ioi 0).indicator (fun t : ℝ => Real.exp (-2 * t)) := by
  funext t
  by_cases ht : t ∈ Set.Ioi (0 : ℝ)
  · simp only [kernel, Set.indicator_of_mem ht, ← Real.exp_nat_mul]
    congr 1
    ring
  · simp only [kernel, Set.indicator_of_notMem ht, zero_pow (by decide : (2 : ℕ) ≠ 0)]

private theorem kernel_L2 : MemLp kernel 2 volume := by
  apply (memLp_two_iff_integrable_sq kernel_L1.aestronglyMeasurable).mpr
  rw [kernel_sq]
  have hi := integrableOn_exp_mul_Ioi (a := -2) (by norm_num) 0
  exact hi.integrable_indicator measurableSet_Ioi

private theorem kernel_energy : (∫⁻ t : ℝ, ENNReal.ofReal (kernel t ^ 2)) =
    ENNReal.ofReal (1 / 2) := by
  rw [← ofReal_integral_eq_lintegral_ofReal kernel_L2.integrable_sq
    (Filter.Eventually.of_forall fun t => sq_nonneg (kernel t)), kernel_sq,
    integral_indicator measurableSet_Ioi, integral_exp_mul_Ioi (by norm_num)]
  norm_num

private theorem kernel_transform (ω : ℂ) (hω : 0 ≤ ω.im) :
    (∫ t : ℝ in Set.Ioi 0,
      (kernel t : ℂ) * Complex.exp (Complex.I * ω * (t : ℂ))) =
      (1 - Complex.I * ω)⁻¹ := by
  have hre : (Complex.I * ω - 1).re < 0 := by
    simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, Complex.one_re]
    linarith
  calc
    _ = ∫ t : ℝ in Set.Ioi 0, Complex.exp ((Complex.I * ω - 1) * (t : ℂ)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      simp only [kernel, Set.indicator_of_mem ht, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    _ = _ := by
      rw [integral_exp_mul_complex_Ioi hre]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
      rw [show Complex.I * ω - 1 = -(1 - Complex.I * ω) by ring,
        neg_div_neg_eq, one_div]

example :
    (∫ t : ℝ in Set.Ioi 0,
      (kernel t : ℂ) * Complex.exp (Complex.I * (1 : ℂ) * (t : ℂ))) =
      (1 - Complex.I)⁻¹ := by
  simpa only [mul_one] using kernel_transform 1 (by norm_num)

example :
    (∫ t : ℝ in Set.Ioi 0,
      (kernel t : ℂ) * Complex.exp (Complex.I * (1 + Complex.I) * (t : ℂ))) =
      (2 - Complex.I)⁻¹ := by
  have h := kernel_transform (1 + Complex.I) (by norm_num)
  convert h using 1
  congr 1
  simp only [mul_add, mul_one, Complex.I_mul_I]
  ring

example :
    (∫⁻ x : ℝ, ENNReal.ofReal (‖∫ t : ℝ in Set.Ioi 0,
      (kernel t : ℂ) * Complex.exp (Complex.I * (x : ℂ) * (t : ℂ))‖ ^ 2)) =
        ENNReal.ofReal Real.pi := by
  have he := (MathlibExt.Physics.causalSusceptibility_upperHalfPlane
    kernel kernel_causal kernel_L1 kernel_L2).2.2.2.2.2.1
  rw [kernel_energy, ← ENNReal.ofReal_mul (mul_pos zero_lt_two Real.pi_pos).le] at he
  convert he using 1
  congr 1
  ring

example :
    let F : ℂ → ℂ := fun ω => ∫ t : ℝ in Set.Ioi 0,
      (kernel t : ℂ) * Complex.exp (Complex.I * ω * (t : ℂ))
    let E : ℝ≥0∞ := ENNReal.ofReal (2 * Real.pi) *
      ∫⁻ t : ℝ, ENNReal.ofReal (kernel t ^ 2)
    DifferentiableAt ℂ F (1 + Complex.I) ∧
      ContinuousWithinAt F {ω : ℂ | 0 ≤ ω.im} 1 ∧
      UniformContinuousOn F {ω : ℂ | 0 ≤ ω.im} ∧
      ‖F (1 + Complex.I)‖ ≤ (eLpNorm kernel 1 volume).toReal ∧
      MemLp (fun x : ℝ => F ((x : ℂ) + Complex.I)) 2 volume ∧
      (∫⁻ x : ℝ, ENNReal.ofReal (‖F ((x : ℂ) + Complex.I)‖ ^ 2)) ≤ E ∧
      (∫⁻ x : ℝ, ENNReal.ofReal (‖F (x : ℂ)‖ ^ 2)) = E ∧ E < ⊤ ∧
      (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
        ∀ ω : ℂ, 0 ≤ ω.im → R ≤ ‖ω‖ → ‖F ω‖ < ε) ∧
      F (-1 + Complex.I) = star (F (1 + Complex.I)) ∧
      (F (-1)).re = (F 1).re ∧ (F (-1)).im = -(F 1).im := by
  intro F E
  obtain ⟨hd, hc, hu, hb, hl, he, hf, hv, hs, hr, hi⟩ :=
    MathlibExt.Physics.causalSusceptibility_upperHalfPlane kernel kernel_causal kernel_L1 kernel_L2
  have hm : (1 + Complex.I : ℂ) ∈ {ω : ℂ | 0 < ω.im} := by norm_num
  have hn : 0 ≤ (1 + Complex.I : ℂ).im := by norm_num
  have ho : IsOpen {ω : ℂ | 0 < ω.im} :=
    isOpen_lt continuous_const Complex.continuous_im
  have hline := hl 1 (by norm_num)
  refine ⟨(hd _ hm).differentiableAt (ho.mem_nhds hm), hc 1 (by norm_num), hu, hb _ hn, ?_, ?_,
    he, hf, hv, ?_, ?_, ?_⟩
  · simpa only [Complex.ofReal_one, one_mul] using hline.1
  · simpa only [Complex.ofReal_one, one_mul] using hline.2
  · have h := hs (1 + Complex.I) hn
    have hz : -star (1 + Complex.I : ℂ) = -1 + Complex.I := by
      apply Complex.ext <;> norm_num [Complex.star_def]
    rw [hz] at h
    exact h
  · simpa only [Complex.ofReal_neg, Complex.ofReal_one] using hr 1
  · simpa only [Complex.ofReal_neg, Complex.ofReal_one] using hi 1

end MathlibExtTest.Physics.CausalSusceptibility
