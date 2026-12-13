/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Probability.WinnerSilenceSingletonScale
public meta import CSLibExt.Algorithms.Lean.Probability.WinnerSilenceSingletonScale

import Mathlib.Tactic
open SingletonScale
example : fraction (fun _ : Bool => (1:ℝ)) = 2/3 := by
  norm_num [fraction,Fintype.sum_bool,Fintype.prod_bool]
example : fraction (fun b : Bool => if b then (2:ℝ) else 1)=3/5 := by
  norm_num [fraction,Fintype.sum_bool,Fintype.prod_bool]
