/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.PolarizationOrderDefect
import Mathlib.Tactic

open BooleanCube Finset
open scoped BigOperators

example (u v : ℝ) (h : u < v) :
    let f := fun (_ : Unit) (x y : Bool) => if x=y then v else u
    let row := fun (g : Unit → Bool → Bool → ℝ) i x (y : Bool) =>
      if y then max (g i x false) (g i x true) else min (g i x false) (g i x true)
    let col := fun (g : Unit → Bool → Bool → ℝ) i (x : Bool) y =>
      if x then max (g i false y) (g i true y) else min (g i false y) (g i true y)
    col (row f) () false true - row (col f) () false true = v-u := by
  intro f row col; have z := ((polarization_order_defect f).1 ()).2.2.1
  calc
    _ = _ := z
    _ = v-u := by simp [f]; grind
