/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.OttAntonsenOrder
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.NormNum

open Complex Filter Set Topology
open WantedExt.Biology.Neuroscience.OttAntonsenWanted
open Domains.Biology.Neuroscience.OttAntonsenOrder

-- With K = 8 and r = i/2, the linear and cubic terms sum to 1.
example : orderField 8 0 3 3 ((1 / 2 : ℝ) • I) = I := by
  rw [orderField_undriven_eq_smul, norm_smul, norm_I, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ)), smul_smul]
  norm_num

-- At t = 0 the affine curve is on the positive imaginary ray. Independently of the
-- reduction, its norm is locally t + 1/2, and its normalized phase is locally i.
example :
    HasDerivAt (fun t : ℝ => ‖((t + 1 / 2 : ℝ) : ℂ) * I‖) 1 0 ∧
      HasDerivAt (fun t : ℝ =>
        (((t + 1 / 2 : ℝ) : ℂ) * I) / (‖((t + 1 / 2 : ℝ) : ℂ) * I‖ : ℂ)) 0 0 := by
  have hpositive : ∀ᶠ t : ℝ in 𝓝 0, 0 < t + 1 / 2 := by
    filter_upwards [Ioi_mem_nhds (by norm_num : -(1 / 2 : ℝ) < 0)] with t ht
    have ht' : 0 - 1 / 2 < t := by simpa only [mem_Ioi, zero_sub] using ht
    exact sub_lt_iff_lt_add.mp ht'
  have hnorm : ∀ᶠ t : ℝ in 𝓝 0, ‖((t + 1 / 2 : ℝ) : ℂ) * I‖ = t + 1 / 2 := by
    filter_upwards [hpositive] with t ht
    rw [norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  have ha := (hasDerivAt_id (0 : ℝ)).add_const (1 / 2)
  refine ⟨ha.congr_of_eventuallyEq hnorm, (hasDerivAt_const (0 : ℝ) I).congr_of_eventuallyEq ?_⟩
  filter_upwards [hnorm, hpositive] with t ht hpos
  rw [ht]
  exact (mul_div_cancel_left₀ I (Complex.ofReal_ne_zero.mpr hpos.ne'))

-- The same curve is a client of the theorem: its tangent at zero is the order field.
example :
    HasDerivAt (fun t : ℝ => ‖((t + 1 / 2 : ℝ) : ℂ) * I‖) 1 0 ∧
      HasDerivAt (fun t : ℝ =>
        (((t + 1 / 2 : ℝ) : ℂ) * I) / (‖((t + 1 / 2 : ℝ) : ℂ) * I‖ : ℂ)) 0 0 := by
  let r : ℝ → ℂ := fun t => ((t + 1 / 2 : ℝ) : ℂ) * I
  have h0 : r 0 = (1 / 2 : ℝ) • I := by
    simp [r, Complex.real_smul]
  have hn : ‖r 0‖ = 1 / 2 := by
    rw [h0, norm_smul, norm_I, mul_one, Real.norm_eq_abs]
    norm_num
  have hfield : orderField 8 0 3 3 (r 0) = I := by
    rw [orderField_undriven_eq_smul, hn, h0, smul_smul]
    norm_num
  have hr : HasDerivAt r (orderField 8 0 3 3 (r 0)) 0 := by
    rw [hfield]
    simpa only [r, id_eq, Complex.ofReal_one, one_mul] using
      ((hasDerivAt_id (0 : ℝ)).add_const (1 / 2)).ofReal_comp.mul_const I
  have hne : r 0 ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hn
    norm_num at hn
  have h := hasDerivAt_norm_order 8 3 r 0 hr hne
  norm_num [hn] at h
  exact h
