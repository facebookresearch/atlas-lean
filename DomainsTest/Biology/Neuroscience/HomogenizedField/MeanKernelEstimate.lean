/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.HomogenizedField.MeanKernelEstimate
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-! # Tests of two-scale normalization, signed input and finite-time comparison -/

open Domains.Biology.Neuroscience.HomogenizedField MeasureTheory Set Real
open scoped BoundedContinuousFunction NNReal

noncomputable section

namespace HomogenizedFieldTest

private def boxDensity (scale : C(UnitAddCircle, ℝ)) (h : ∀ y, 0 < scale y) : Projection where
  shape := (Icc (-(1 / 2)) (1 / 2)).indicator (fun _ => 1)
  measurable := measurable_const.indicator measurableSet_Icc
  nonneg _ := indicator_nonneg (fun _ _ => zero_le_one) _
  integrable := (integrable_indicator_iff measurableSet_Icc).2 (by simp)
  mass := by rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc]; norm_num
  scale := scale
  pos := h

private def flat : Projection := boxDensity (ContinuousMap.const _ 1) fun _ => zero_lt_one

private def varying : Projection := boxDensity
  ⟨fun y => 2 + (AddCircle.toCircle y : ℂ).re, continuous_const.add
    (Complex.continuous_re.comp (continuous_subtype_val.comp AddCircle.continuous_toCircle))⟩
  fun y => by
    have h := (abs_le.mp (Complex.abs_re_le_norm (AddCircle.toCircle y))).1
    simp only [Circle.norm_coe] at h
    change 0 < 2 + (AddCircle.toCircle y : ℂ).re
    linarith

private theorem different_widths : varying.scale 0 = 3 ∧
    varying.scale ((↑(1 / 2 : ℝ)) : UnitAddCircle) = 1 := by
  change 2 + (AddCircle.toCircle (0 : UnitAddCircle) : ℂ).re = 3 ∧ _
  constructor
  · norm_num
  · change 2 + (AddCircle.toCircle (↑(1 / 2 : ℝ) : UnitAddCircle) : ℂ).re = 1
    rw [AddCircle.toCircle_apply_mk, div_one, show 2 * π * (1 / 2) = π by ring,
      Circle.coe_exp, Complex.exp_pi_mul_I]
    norm_num

private theorem varying_peak : varying.kernel (0, 0) ≠
    varying.kernel (0, (↑(1 / 2 : ℝ) : UnitAddCircle)) := by
  simp only [Projection.kernel, different_widths.1, different_widths.2, zero_div, div_one]
  norm_num [varying, boxDensity, indicator_of_mem]

private theorem flat_exact : flat.error = 0 := by
  have hm (x : ℝ) : flat.mean x = flat.kernel (x, 0) := by
    change (∫ _y : UnitAddCircle, flat.kernel (x, 0)) = _
    simp [integral_const, Measure.real, AddCircle.measure_univ]
  change (∫ z : Site, |flat.kernel z - flat.mean z.1|) = 0
  simp_rw [hm]
  simp [Projection.kernel, flat, boxDensity]

private def constantLaw (c : ℝ) (hc : c ∈ Icc 0 1) : FiringLaw :=
  ⟨fun _ => c, fun _ => hc, 0, LipschitzWith.const c⟩

private def network (f : Bool → FiringLaw) : Circuit where
  kernel q p := if q = p then flat else varying
  firing := f
  tau := 2
  tau_pos := by norm_num

private theorem constant_input (k : Projection) (a : Bool) (u : Site →ᵇ ℝ) (z : Site)
    (c : ℝ) (hc : c ∈ Icc 0 1) : k.input a (constantLaw c hc) u z = c := by
  change (∫ w : Site, k.weight a w * c) = c
  rw [integral_mul_const, k.weight_mass, one_mul]

private def signedNet := network fun q => if q then constantLaw (3 / 4) (by constructor <;> norm_num)
  else constantLaw (1 / 4) (by constructor <;> norm_num)

private theorem negative_drive (u : Bool → Site →ᵇ ℝ) (p a : Bool) (z : Site) :
    signedNet.drive a u p z = -(1 / 2) := by
  unfold Circuit.drive
  simp only [signedNet, network, Bool.false_eq_true, ↓reduceIte, constant_input]
  norm_num

private def logistic : FiringLaw := FiringLaw.ofDerivative sigmoid 2 0
  (fun x => ⟨sigmoid_nonneg x, sigmoid_le_one x⟩) differentiable_sigmoid
  (fun x => by rw [deriv_sigmoid]; exact mul_nonneg (sigmoid_nonneg _) (sub_nonneg.mpr
    (sigmoid_le_one _))) ⟨1, by
    rintro _ ⟨x, rfl⟩; rw [deriv_sigmoid]
    exact (mul_le_of_le_one_right (sigmoid_nonneg x) (by linarith [sigmoid_nonneg x])).trans
      (sigmoid_le_one x)⟩

private theorem logistic_active : logistic.rate 0 < logistic.rate 1 := by
  apply sigmoid_lt; norm_num

private theorem logistic_negative (p a : Bool) (z : Site) :
    (network fun _ => logistic).drive a (fun q => BoundedContinuousFunction.const Site
      (if q then 1 else 0)) p z < 0 := by
  have h (k : Projection) (b : ℝ) : k.input a logistic
      (BoundedContinuousFunction.const Site b) z = logistic.rate b := by
    change (∫ w : Site, k.weight a w * logistic.rate b) = _
    rw [integral_mul_const, k.weight_mass, one_mul]
  simp only [Circuit.drive, network, Bool.false_eq_true, ↓reduceIte, h, sub_neg]
  exact logistic_active

private theorem logistic_zero_drive (p a : Bool) (z : Site) :
    (network fun _ => logistic).drive a (fun _ => 0) p z = 0 := by
  have h (k : Projection) : k.input a logistic 0 z = sigmoid 0 := by
    change (∫ w : Site, k.weight a w * sigmoid ((2 : ℝ) * (0 - 0))) = _
    rw [integral_mul_const, k.weight_mass]; norm_num
  simp [Circuit.drive, network, h]

private theorem logistic_full_mild (T : ℝ) :
    (network fun _ => logistic).IsMild false T (fun _ _ => 0) := by
  constructor
  · exact fun _ => continuousOn_const
  · intro p t _ z; simp [logistic_zero_drive]
  · intro p t _ z; simp [logistic_zero_drive]

private def zeroNet := network fun _ => constantLaw 0 ⟨le_rfl, zero_le_one⟩

private theorem zero_drive (u : Bool → Site →ᵇ ℝ) (p a : Bool) (z : Site) :
    zeroNet.drive a u p z = 0 := by simp [Circuit.drive, zeroNet, network, constant_input]

private theorem zero_line (T : ℝ) : zeroNet.IsLineMild T (fun _ _ => 0) := by
  have h (p : Bool) (x : ℝ) : zeroNet.lineDrive (fun _ => 0) p x = 0 := by
    simp [Circuit.lineDrive, zeroNet, network, constantLaw, convolution_mul]
  constructor
  · exact fun _ => continuousOn_const
  · intro p t _ x; simp [h p x]
  · intro p t _ x; simp [h p x]

private def free (t : ℝ) (p : Bool) : Site →ᵇ ℝ :=
  exp (-zeroNet.speed p * t) • BoundedContinuousFunction.const Site (if p then -2 else 1)

private theorem free_mild (T : ℝ) : zeroNet.IsMild false T free := by
  constructor
  · intro p; unfold free; fun_prop
  · intro p t _ z; simp [zero_drive]
  · intro p t _ z; simp [zero_drive, free]

private theorem unequal_start : separation (free 0) (fun _ => liftLine 0) = 3 := by
  have hz : liftLine 0 = 0 := rfl
  norm_num [separation, free, hz, dist_zero_right]

private theorem comparison_client (T : ℝ) (hT : 0 ≤ T) :
    separation (free T) (fun _ => liftLine 0) ≤
      (3 + (zeroNet.defect false + zeroNet.tau⁻¹ * zeroNet.defect true) * T) *
        exp (((1 + zeroNet.tau⁻¹) * zeroNet.gain) * T) := by
  simpa only [unequal_start] using finite_time_mean_kernel hT (free_mild T) (zero_line T)

private theorem initial_boundary : ‖free 0 false‖ = 1 := by simp [free]

private theorem unit_box_client (T t : ℝ) (ht : t ∈ Icc 0 T) : ‖free t false‖ ≤ 1 :=
  (free_mild T).unit_box ht initial_boundary.le

end HomogenizedFieldTest
