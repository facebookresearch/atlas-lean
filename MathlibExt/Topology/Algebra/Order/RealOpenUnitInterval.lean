/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua, Avocado
-/

module

public import Mathlib.Topology.Algebra.Field
public import Mathlib.Topology.Algebra.Order.Group
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Explicit homeomorphism from the real line to the open unit interval

The map `x ↦ (1+x/(1+|x|))/2` is a homeomorphism `ℝ ≃ (0,1)`. Its inverse sends `t` to
`(2t-1)/(1-|2t-1|)`.

The first stage maps the real line to `(-1,1)` by `x/(1+|x|)`; an affine map then gives the open
unit interval.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Real

/-- **Real-line homeomorphism with the open unit interval.** `realHomeomorphUnitOpenInterval :
ℝ ≃ₜ (0,1)` is `x ↦ (1+x/(1+|x|))/2`, with inverse `t ↦ (2t-1)/(1-|2t-1|)`. The target has
its interval subspace topology. -/
noncomputable def realHomeomorphUnitOpenInterval :
    ℝ ≃ₜ Set.Ioo (0 : ℝ) 1 where
  toFun x := ⟨(1 + x / (1 + |x|)) / 2, by
    have hden : 0 < 1 + |x| := by positivity
    have hsmall : |x / (1 + |x|)| < 1 := by
      rw [abs_div, abs_of_pos hden]
      exact (div_lt_one hden).mpr (by linarith)
    obtain ⟨hleft, hright⟩ := abs_lt.mp hsmall
    constructor <;> linarith⟩
  invFun t := (2 * (t : ℝ) - 1) / (1 - |2 * (t : ℝ) - 1|)
  left_inv x := by
    have hden : 0 < 1 + |x| := by positivity
    have hy : 2 * ((1 + x / (1 + |x|)) / 2) - 1 =
        x / (1 + |x|) := by ring
    change
      (2 * ((1 + x / (1 + |x|)) / 2) - 1) /
        (1 - |2 * ((1 + x / (1 + |x|)) / 2) - 1|) = x
    rw [hy, abs_div, abs_of_pos hden]
    have hinv : 1 - |x| / (1 + |x|) = 1 / (1 + |x|) := by
      calc
        1 - |x| / (1 + |x|) =
            (1 + |x|) / (1 + |x|) - |x| / (1 + |x|) := by
          rw [div_self hden.ne']
        _ = ((1 + |x|) - |x|) / (1 + |x|) := (sub_div _ _ _).symm
        _ = 1 / (1 + |x|) := by rw [add_sub_cancel_right]
    rw [hinv, div_div]
    simp [hden.ne']
  right_inv t := by
    apply Subtype.ext
    have hsmall : |2 * (t : ℝ) - 1| < 1 := by
      rw [abs_lt]
      constructor <;> linarith [t.property.1, t.property.2]
    have hden : 0 < 1 - |2 * (t : ℝ) - 1| := sub_pos.mpr hsmall
    have habs :
        |(2 * (t : ℝ) - 1) / (1 - |2 * (t : ℝ) - 1|)| =
          |2 * (t : ℝ) - 1| / (1 - |2 * (t : ℝ) - 1|) := by
      rw [abs_div, abs_of_pos hden]
    have hinv :
        1 + |2 * (t : ℝ) - 1| / (1 - |2 * (t : ℝ) - 1|) =
          1 / (1 - |2 * (t : ℝ) - 1|) := by
      calc
        1 + |2 * (t : ℝ) - 1| / (1 - |2 * (t : ℝ) - 1|) =
            (1 - |2 * (t : ℝ) - 1|) / (1 - |2 * (t : ℝ) - 1|) +
              |2 * (t : ℝ) - 1| / (1 - |2 * (t : ℝ) - 1|) := by
          rw [div_self hden.ne']
        _ = ((1 - |2 * (t : ℝ) - 1|) + |2 * (t : ℝ) - 1|) /
              (1 - |2 * (t : ℝ) - 1|) := (add_div _ _ _).symm
        _ = 1 / (1 - |2 * (t : ℝ) - 1|) := by rw [sub_add_cancel]
    change
      (1 + ((2 * (t : ℝ) - 1) / (1 - |2 * (t : ℝ) - 1|)) /
        (1 + |(2 * (t : ℝ) - 1) / (1 - |2 * (t : ℝ) - 1|)|)) / 2 =
          (t : ℝ)
    rw [habs, hinv, div_div]
    simp only [mul_one_div_cancel hden.ne', div_one]
    ring
  continuous_toFun := by
    apply Continuous.subtype_mk
    have hden : Continuous (fun x : ℝ => 1 + |x|) :=
      continuous_const.add continuous_abs
    have hpos (x : ℝ) : 0 < 1 + |x| := by positivity
    have hquot : Continuous (fun x : ℝ => x / (1 + |x|)) :=
      continuous_id.div hden (fun x => (hpos x).ne')
    exact (continuous_const.add hquot).div_const 2
  continuous_invFun := by
    have hnum : Continuous (fun t : Set.Ioo (0 : ℝ) 1 => 2 * (t : ℝ) - 1) :=
      (continuous_const.mul continuous_subtype_val).sub continuous_const
    exact hnum.div (continuous_const.sub hnum.abs) (fun t => by
      have hsmall : |2 * (t : ℝ) - 1| < 1 := by
        rw [abs_lt]
        constructor <;> linarith [t.property.1, t.property.2]
      exact (sub_pos.mpr hsmall).ne')

/-- The interval homeomorphism sends a real number x to (1 + x/(1 + |x|))/2. -/
@[simp]
theorem realHomeomorphUnitOpenInterval_apply (x : ℝ) :
    (realHomeomorphUnitOpenInterval x).val = (1 + x / (1 + |x|)) / 2 :=
  rfl

/-- The inverse interval homeomorphism sends t to (2t - 1)/(1 - |2t - 1|). -/
@[simp]
theorem realHomeomorphUnitOpenInterval_symm_apply (t : Set.Ioo (0 : ℝ) 1) :
    realHomeomorphUnitOpenInterval.symm t =
      (2 * (t : ℝ) - 1) / (1 - |2 * (t : ℝ) - 1|) :=
  rfl

end Real
