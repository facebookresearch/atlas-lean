/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Strict concavity of a Laplace transform in the speed

After the substitution `a = v t`, the derivative in `v` is an integral of `ψ(v t)`
with a strictly positive weight independent of `v`. Equal derivatives at two different speeds
would give equal dilates almost everywhere, although their masses scale inversely with speed.
This handles jumps, including a drop at the last possible age, without differentiating `ψ`.
-/

@[expose] public section

open MeasureTheory Real Set Filter Topology

namespace EulerLotka

/-- The integral of `ψ(a) exp(-ra/v)` is strictly concave in the speed `v > 0`.

* The density `ψ` is measurable on `ℝ` and integrable on the positive half-line.
* It is nonnegative and nonincreasing on the positive half-line.
* Its integral on the positive half-line is strictly positive; it need not equal one.
* The discount rate `r` is positive.

Sources: A. Olivier, arXiv:1602.06970v2, Theorem 4(i), pp. 8–9; nonsmooth extension here. -/
theorem strictConcaveOn_speedLaplace {ψ : ℝ → ℝ} (hm : Measurable ψ)
    (hi : IntegrableOn ψ (Ioi 0)) (hn : ∀ a > 0, 0 ≤ ψ a)
    (hpos : 0 < ∫ a in Ioi 0, ψ a) (ha : AntitoneOn ψ (Ioi 0)) {r : ℝ} (hr : 0 < r) :
    StrictConcaveOn ℝ (Ioi 0) (fun v : ℝ => ∫ a in Ioi 0, ψ a * exp (-(r * a) / v)) := by
  let F (v a : ℝ) := ψ a * exp (-(r * a) / v)
  let D (v a : ℝ) := ψ a * (r * a / v * exp (-(r * a) / v)) / v
  let K (t : ℝ) := r * t * exp (-(r * t))
  have mem : ∀ᵐ a ∂volume.restrict (Ioi (0 : ℝ)), 0 < a := ae_restrict_mem measurableSet_Ioi
  have unit (x : ℝ) : x * exp (-x) ≤ 1 := by
    rw [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]
    linarith [add_one_le_exp x]
  have derivF {v : ℝ} (hv : 0 < v) (a : ℝ) : HasDerivAt (F · a) (D v a) v := by
    convert (((hasDerivAt_const v (-(r * a))).div (hasDerivAt_id v) hv.ne').exp.const_mul
      (ψ a)) using 1 <;> dsimp [F, D]; ring
  have der {v : ℝ} (hv : 0 < v) : HasDerivAt (fun u => ∫ a in Ioi 0, F u a)
      (∫ t in Ioi 0, K t * ψ (v * t)) v := by
    have hint : IntegrableOn (F v) (Ioi 0) := by
      apply hi.mono' (by dsimp [F]; fun_prop)
      filter_upwards [mem] with a ha'
      dsimp [F]
      rw [abs_of_nonneg (mul_nonneg (hn a ha') (exp_pos _).le)]
      exact mul_le_of_le_one_right (hn a ha') (exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_pos hr ha').le) hv.le))
    have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := D) (μ := volume.restrict (Ioi 0))
      (bound := fun a => ψ a / (v / 2)) (Ioi_mem_nhds (show v / 2 < v by linarith))
      (.of_forall fun x => by dsimp [F]; fun_prop) hint (by dsimp [D]; fun_prop)
      (mem.mono fun a ha' x hx => by
        have hx' : v / 2 < x := hx
        have hx₀ : 0 < x := by linarith
        have hψ := hn a ha'
        dsimp [D]
        rw [abs_of_nonneg (by positivity)]
        apply (div_le_div_of_nonneg_right _ hx₀.le).trans
          (div_le_div_of_nonneg_left hψ (by positivity) hx'.le)
        apply mul_le_of_le_one_right hψ
        simpa only [neg_div] using unit (r * a / x)) (hi.div_const _)
      (.of_forall fun a x hx => derivF (lt_trans (half_pos hv) hx) a)
    have changeVar := integral_comp_mul_left_Ioi' (D v) 0 hv
    simp only [mul_zero, smul_eq_mul, ← integral_const_mul] at changeVar
    convert hdiff.2 using 1
    rw [← changeVar]
    apply integral_congr_ae (.of_forall fun t => ?_)
    dsimp [K, D]
    rw [show -(r * (v * t)) / v = -(r * t) by field_simp]
    field_simp
  have kit {v : ℝ} (hv : 0 < v) : IntegrableOn (fun t => K t * ψ (v * t)) (Ioi 0) := by
    have hs := (integrableOn_Ioi_comp_mul_left_iff ψ 0 hv).mpr (by simpa using hi)
    apply hs.mono' (by dsimp [K]; fun_prop)
    filter_upwards [mem] with t ht
    have hψ := hn _ (mul_pos hv ht)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (mul_pos hr ht).le (exp_pos _).le) hψ)]
    exact mul_le_of_le_one_left hψ (unit (r * t))
  apply StrictAntiOn.strictConcaveOn_of_deriv (convex_Ioi _)
    (fun v hv => (der hv).continuousAt.continuousWithinAt)
  intro v hv u hu hvu
  rw [interior_Ioi] at hv hu
  rw [(der hu).deriv, (der hv).deriv]
  have le : (fun t => K t * ψ (u * t)) ≤ᵐ[volume.restrict (Ioi 0)]
      fun t => K t * ψ (v * t) := by
    filter_upwards [mem] with t ht
    exact mul_le_mul_of_nonneg_left (ha (mul_pos hv ht) (mul_pos hu ht)
      (mul_le_mul_of_nonneg_right hvu.le ht.le)) (mul_pos (mul_pos hr ht) (exp_pos _)).le
  apply lt_of_le_of_ne (integral_mono_ae (kit hu) (kit hv) le)
  intro h
  have he := (integral_eq_iff_of_ae_le (kit hu) (kit hv) le).mp h
  have eq : (fun t => ψ (u * t)) =ᵐ[volume.restrict (Ioi 0)] fun t => ψ (v * t) := by
    filter_upwards [he, mem] with t h' ht
    exact mul_left_cancel₀ (mul_pos (mul_pos hr ht) (exp_pos _)).ne' h'
  have bad := integral_congr_ae eq
  simp only [integral_comp_mul_left_Ioi ψ 0 hu, integral_comp_mul_left_Ioi ψ 0 hv,
    mul_zero, smul_eq_mul] at bad
  exact hvu.ne (inv_injective (mul_right_cancel₀ hpos.ne' bad)).symm

end EulerLotka
