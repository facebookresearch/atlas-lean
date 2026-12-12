/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.OppositeRangeMissTransition
import Mathlib.Tactic

open InformationTheory MeasureTheory

-- With two training observations, expanding by one range on either side
-- makes the two opposite miss events independent.
example : let J := fun j : ℕ => ∫ x in (0:ℝ)..1,x^0*(1-x)^j
    let M := 2*J 2/(2*(1+1)^(0+1:ℕ)); let T := 2*J 3/(6*(1+1+1)^(0+1:ℕ))
    M*M=T := by
  intro J M T
  have h := (opposite_range_miss_transition 0 1 1 (by norm_num) (by norm_num)).2.2.2.2
  have z := h.mpr (by norm_num)
  convert z using 1 <;> norm_num [M,T,J]
