/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Probability.TransposeSearchWeightBalance
public meta import CSLibExt.Algorithms.Lean.Probability.TransposeSearchWeightBalance

open TransposeLaw
example : update (1 : Equiv.Perm (Fin 3)) 2 1=2 := by decide
