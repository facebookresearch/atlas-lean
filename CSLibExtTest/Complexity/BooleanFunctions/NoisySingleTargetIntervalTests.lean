/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.NoisySingleTargetIntervalTests
public meta import CSLibExt.Complexity.BooleanFunctions.NoisySingleTargetIntervalTests

open IntervalTests
private def L (j : Fin 2) := j.val
private def R (j : Fin 2) := j.val+2
#guard answer L R 0 0 && !answer L R 0 1
#guard answer L R 1 0 && answer L R 1 1
#guard !answer L R 2 0 && answer L R 2 1
#guard !answer L R 3 0 && !answer L R 3 1
example : ∃ L R : Fin 2 × Fin 3 → Nat,(∀ j,L j≤R j ∧ R j≤4) ∧ Robust 4 1 L R :=
  (minimum 2 1 (by decide)).2
