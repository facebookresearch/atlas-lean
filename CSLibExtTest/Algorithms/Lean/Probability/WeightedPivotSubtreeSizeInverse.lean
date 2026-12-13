/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Probability.WeightedPivotSubtreeSizeInverse
public meta import CSLibExt.Algorithms.Lean.Probability.WeightedPivotSubtreeSizeInverse

import Mathlib.Tactic
open PivotSize
example : mean (fun i : Fin 2 => if i=0 then 1 else 3) 0 = 5/4 := by
  norm_num [mean,Fin.sum_univ_two,Finset.sum_filter]
