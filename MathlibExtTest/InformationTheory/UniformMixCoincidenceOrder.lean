/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.UniformMixCoincidenceOrder
import Mathlib.Tactic

open InformationTheory Set

-- One high category and two low ones have exactly one nonzero blind contrast.
example : let p := (1/3:ℝ); let r := (1/2:ℝ); let A := fun d : ℝ => 1+(1-p)*d
    let a := fun d : ℝ => 1-p*d; let v := fun d : ℝ => p*(1-p)*d^2
    let gap := fun d : ℝ => ((1-r+r*A d)^2-(1-r+r*a d)^2)/(1+r^2*v d)-
      r*((A d)^2-(a d)^2)/(1+v d)
    ∃! d : ℝ,d∈Ioo 0 3 ∧ gap d=0 := by
  intro p r A a v gap
  have H := (uniform_mix_coincidence_order r (by constructor <;> norm_num [r])).2 p
    (by constructor <;> norm_num [p])
  obtain ⟨t,ti,pin⟩ := H.2 (by norm_num [p]); have bound : 1/p=3 := by norm_num [p]
  refine ⟨t,⟨bound ▸ ti,sub_eq_zero.mpr ((pin t ti).1.mpr rfl)⟩,?_⟩
  rintro d ⟨di,z⟩; exact (pin d (bound.symm ▸ di)).1.mp (sub_eq_zero.mp z)
