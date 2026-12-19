/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.OddReturnMiddleModeAlias
import Mathlib.Tactic

open InformationTheory

-- Both sign patterns are admissible (magnitudes sum to 9/10). Their gains differ by 9/2.
example : let f := fun n : ℕ => (8/20:ℝ)^n+(7/20:ℝ)^n+(3/20:ℝ)^n
    let h := fun n : ℕ => (9/2:ℝ)*((8/20:ℝ)^n+(-7/20:ℝ)^n+(3/20:ℝ)^n)
    f 1=h 1 ∧ f 3=h 3 ∧ f 5≠h 5 := by
  intro f h
  have u := (odd_return_middle_mode_alias (8/20) (7/20) (3/20) 1 (9/2) (8/20) (-7/20) (3/20)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mpr
    (Or.inr (by norm_num))
  simpa only [one_mul] using And.intro u.1 (And.intro u.2 (show f 5≠h 5 by norm_num [f,h]))
