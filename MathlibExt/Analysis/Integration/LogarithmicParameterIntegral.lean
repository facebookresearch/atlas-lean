/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Continuous extension of the logarithmic difference quotient

Integrating powers in the exponent gives the continuous extension of $(x^y-1)/\log x$ on the
unit square, including its two singular edges. Integrating in the spatial coordinate gives
$\log(1+y)$.
-/

public section

open Set Real MeasureTheory Filter
open scoped Topology

namespace LogarithmicParameterIntegral

private noncomputable abbrev K (x y : ℝ) := ∫ s in (0 : ℝ)..y, x ^ s
private abbrev S := Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)

private theorem quotient (x y : ℝ) (hx : 0 < x) (hn : x ≠ 1) : K x y = (x ^ y - 1) / log x := by
  have hl : log x ≠ 0 := (Real.log_ne_zero_of_pos_of_ne_one hx hn)
  apply (eq_div_iff hl).mpr
  simp_rw [K, rpow_def_of_pos hx]
  rw [mul_comm, intervalIntegral.mul_integral_comp_mul_left]; simp

private theorem left_edge {y : ℝ} (hy : 0 ≤ y) : K 0 y = 0 := by
  calc K 0 y = ∫ _s in (0 : ℝ)..y, (0 : ℝ) := by
         apply intervalIntegral.integral_congr_ae
         exact Eventually.of_forall fun s hs => Real.zero_rpow (uIoc_of_le hy ▸ hs).1.ne'
       _ = 0 := by simp

private theorem lim_zero {z : ℝ × ℝ} (hy : z.2 = 0) :
    ContinuousWithinAt (fun w : ℝ × ℝ => K w.1 w.2) S z := by
  change Tendsto _ _ (𝓝 (K z.1 z.2))
  simp only [hy, K, intervalIntegral.integral_same]
  apply squeeze_zero'
  · filter_upwards [self_mem_nhdsWithin] with w hw
    exact intervalIntegral.integral_nonneg hw.2 (fun _ _ => rpow_nonneg hw.1.1 _)
  · filter_upwards [self_mem_nhdsWithin] with w hw
    have H := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun s : ℝ => w.1 ^ s) (a := 0) (b := w.2) (C := 1) (fun s hs => by
        rw [Real.norm_of_nonneg (rpow_nonneg hw.1.1 s)]
        exact Real.rpow_le_one hw.1.1 hw.1.2 (uIoc_of_le hw.2 ▸ hs).1.le)
    exact (le_abs_self _).trans (by simpa [abs_of_nonneg hw.2] using H)
  · simpa only [← hy] using continuous_snd.continuousWithinAt.tendsto (s := S) (x := z)

private theorem cont_kernel : ContinuousOn (fun z : ℝ × ℝ => K z.1 z.2) S := by
  intro z hz
  rcases (show 0 ≤ z.2 from hz.2).eq_or_lt with hy | hy
  · exact lim_zero hy.symm
  have he (w : ℝ × ℝ) : K w.1 w.2 = w.2 * ∫ s in (0 : ℝ)..1, w.1 ^ (w.2 * s) := by
    rw [intervalIntegral.mul_integral_comp_mul_left]; simp [K]
  simp_rw [he]
  apply continuous_snd.continuousWithinAt.mul
  apply intervalIntegral.continuousWithinAt_of_dominated_interval (bound := fun _ => (1 : ℝ))
  · exact Eventually.of_forall fun w => (by fun_prop : Measurable (fun s : ℝ => w.1 ^ (w.2 * s))
      ).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with w hw
    exact Eventually.of_forall fun s hs => by
      rw [Real.norm_of_nonneg (rpow_nonneg hw.1.1 _)]
      have hs0 : 0 < s := (uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hs).1
      exact Real.rpow_le_one hw.1.1 hw.1.2 (mul_nonneg hw.2 hs0.le)
  · exact intervalIntegrable_const
  · exact Eventually.of_forall fun s hs => continuous_fst.continuousWithinAt.rpow
      (continuous_snd.mul continuous_const).continuousWithinAt
      (Or.inr (mul_pos hy (uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hs).1))

/-- **Joint continuous extension of the logarithmic difference quotient.**
For $0\le x\le1$ and $y\ge0$, let $K(x,y)=\int_0^y x^s\,ds$. This is jointly continuous,
including the corner $(0,0)$. It equals $(x^y-1)/\log x$ for $0<x<1$ and has edge values
$K(0,y)=0$ and $K(1,y)=y$. In particular the slice $y=1$ continuously extends
$(x-1)/\log x$ across both endpoints.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §9.1, Example
9.1.3, p. 67, asserts the extensions on the unit square and interval; Exercise 9.1.1(a,b), p. 68,
asks for proofs. The integral representation, edge values and extension to $y\ge0$ are derived
here. -/
theorem continuous_extension :
    ContinuousOn (fun z : ℝ × ℝ => ∫ s in (0 : ℝ)..z.2, z.1 ^ s) (Icc (0 : ℝ) 1 ×ˢ Ici 0) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, ∀ y : ℝ, 0 ≤ y → (∫ s in (0 : ℝ)..y, x ^ s) = (x ^ y - 1) / log x) ∧
      ∀ y : ℝ, 0 ≤ y → (∫ s in (0 : ℝ)..y, (0 : ℝ) ^ s) = 0 ∧
        (∫ s in (0 : ℝ)..y, (1 : ℝ) ^ s) = y := by
  exact ⟨cont_kernel, fun x hx y _ => quotient x y hx.1 hx.2.ne,
    fun y hy => ⟨left_edge hy, by simp⟩⟩

/-- **Integral of the logarithmic quotient with nonnegative exponent.**
For each $y\ge0$, the integral over $0<x<1$ of $(x^y-1)/\log x$ equals $\log(1+y)$.
The two endpoint values do not affect the Lebesgue interval integral.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §9.1, Example 9.1.3,
p. 67, computes the value $\log2$ at $y=1$ by finding the derivative $1/(1+y)$ for $0<y\le1$
and the initial value at zero. The identity for every $y\ge0$ is derived here. -/
theorem integral_quotient (y : ℝ) (hy : 0 ≤ y) :
    (∫ x in (0 : ℝ)..1, (x ^ y - 1) / log x) = log (1 + y) := by
  have hI : IntegrableOn (Function.uncurry (fun x s : ℝ => x ^ s))
      (uIoc (0 : ℝ) 1 ×ˢ uIoc (0 : ℝ) y) volume := by
    apply (integrableOn_const (C := (1 : ℝ)) (by
      rw [uIoc_of_le zero_le_one, uIoc_of_le hy]
      exact (lt_of_le_of_lt (measure_mono (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self))
        ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
          (isCompact_Icc (a := (0 : ℝ)) (b := y))).measure_lt_top).ne)).mono'
    · exact (by fun_prop : Measurable (fun p : ℝ × ℝ => p.1 ^ p.2)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (measurableSet_uIoc.prod measurableSet_uIoc)] with p hp
      rw [uIoc_of_le zero_le_one, uIoc_of_le hy] at hp
      change ‖p.1 ^ p.2‖ ≤ 1
      rw [Real.norm_of_nonneg (rpow_nonneg hp.1.1.le p.2)]
      exact rpow_le_one hp.1.1.le hp.1.2 hp.2.1.le
  calc (∫ x in (0 : ℝ)..1, (x ^ y - 1) / log x) = ∫ x in (0 : ℝ)..1, K x y := by
         apply intervalIntegral.integral_congr_uIoo
         rw [uIoo_of_le zero_le_one]; exact fun x hx => (quotient x y hx.1 hx.2.ne).symm
       _ = ∫ s in (0 : ℝ)..y, ∫ x in (0 : ℝ)..1, x ^ s := intervalIntegral_intervalIntegral_swap hI
       _ = ∫ s in (0 : ℝ)..y, (s + 1)⁻¹ := by
         apply intervalIntegral.integral_congr; rw [uIcc_of_le hy]; intro s hs
         have h : 0 < s + 1 := by linarith [hs.1]
         change (∫ x in (0 : ℝ)..1, x ^ s) = (s + 1)⁻¹
         rw [integral_rpow (Or.inl (by linarith : -1 < s))]; simp [zero_rpow h.ne']
       _ = log (1 + y) := by
         rw [intervalIntegral.integral_comp_add_right (fun x : ℝ => x⁻¹),
           integral_inv_of_pos (by norm_num) (by linarith)]; simp [add_comm]

end LogarithmicParameterIntegral
