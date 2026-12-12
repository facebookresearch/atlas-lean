/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Probability.OneInspectionLinearScoreMinimax
public meta import CSLibExt.Algorithms.Lean.Probability.OneInspectionLinearScoreMinimax

import Mathlib.Data.Fintype.Basic

open OneRead
example : Fair (fun _ : Unit => 2) (fun _ => 1) (fun _ b => if b then 2 else -2) := by
  intro x; simp
