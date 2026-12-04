/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.Pharmacodynamics.EffectCompartment
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Tests: initial effect, nonnegativity, the lag equation, and uniqueness from a zero start. -/

namespace MathlibExtTest.Biology.Biophysics.Pharmacodynamics.EffectCompartment

open MathlibExt.Biology.Biophysics.Pharmacodynamics.EffectCompartment

/-- Initial effect at unit lag rate. -/
example : effectConc 1 2 (fun s => s) 0 = 2 :=
  effectConc_zero 1 2 _

/-- Constant unit input gives a nonnegative effect at time `2`. -/
example : 0 ≤ effectConc 1 0 (fun _ => 1) 2 :=
  effectConc_nonneg (by norm_num) le_rfl (by norm_num) (fun s _ => zero_le_one)

/-- The lag equation at time `2` for constant input. -/
example : HasDerivAt (effectConc 1 0 (fun _ => (1:ℝ)))
    (1 * (1 - effectConc 1 0 (fun _ => (1:ℝ)) 2)) 2 :=
  hasDerivAt_effectConc (fun _ _ => intervalIntegrable_const) continuousAt_const

/-- Uniqueness from a zero start: `1 - exp (-t)`, which solves the lag equation for constant unit
input and starts at `0`, is the effect for `t ≥ 0`. -/
example {t : ℝ} (ht : 0 ≤ t) : effectConc 1 0 (fun _ => 1) t = 1 - Real.exp (-t) := by
  refine (eq_effectConc_of_ode (Ce := fun t => 1 - Real.exp (-t))
    (fun _ _ => intervalIntegrable_const) (Continuous.continuousOn (by fun_prop)) (by simp)
    Set.countable_empty (fun s _ _ => ?_) ht).symm
  exact ((hasDerivAt_neg s).exp.const_sub 1).congr_deriv (by ring)

end MathlibExtTest.Biology.Biophysics.Pharmacodynamics.EffectCompartment
