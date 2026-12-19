/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.StochasticRowEnergyDefect
public meta import MathlibExt.Complexity.StochasticRowEnergyDefect

import Mathlib.Tactic
open RowEnergy
private noncomputable def a (_ _ : Bool) : ℝ := 1/2
example : mix a (fun b => if b then 2 else 0) true = 1 := by norm_num [mix,a,Fintype.sum_bool]
example : mix (fun i j : Bool => if i=j then 1 else 0) (fun _ => 7) false = 7 := by
  norm_num [mix,Fintype.sum_bool]
