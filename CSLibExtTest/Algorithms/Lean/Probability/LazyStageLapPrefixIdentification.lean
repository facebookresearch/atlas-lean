/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Probability.LazyStageLapPrefixIdentification
public meta import CSLibExt.Algorithms.Lean.Probability.LazyStageLapPrefixIdentification

open LapStall
example : excess [0,1/2]=excess [1/2,0] := by simp [excess,mul_comm]
example : (PowerSeries.coeff 2) (excess [(1/2 : ℚ)])=1/4 := by norm_num [excess]
