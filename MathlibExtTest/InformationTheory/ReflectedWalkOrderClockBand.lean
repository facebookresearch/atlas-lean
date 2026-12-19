/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ReflectedWalkOrderClockBand
import Mathlib.Tactic

open InformationTheory Set

-- A three-fifths chance of the extra tick works at every horizon; nine-tenths does not.
example : let ok := fun (t : ℝ) (n : ℕ) => let u := (1/2)^n*(1-t/2)
      let v := (-(1/2))^n*(1-3*t/2); let a := (2+3*u+v)/6; let b := (1-v)/3
      let c := (2-3*u+v)/6; let e := (1+2*v)/3; b^2≤a*e ∧ c*e≤b^2
    (∀ n>0,ok (3/5) n) ∧ ¬∀ n>0,ok (9/10) n := by
  intro ok; constructor
  · exact (reflected_walk_order_clock_band (3/5) (by constructor <;> norm_num)).2.mpr (by norm_num)
  · intro all; have bad := (reflected_walk_order_clock_band (9/10)
      (by constructor <;> norm_num)).2.mp all
    norm_num at bad
