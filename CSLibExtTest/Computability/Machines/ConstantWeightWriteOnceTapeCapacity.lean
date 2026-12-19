/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.ConstantWeightWriteOnceTapeCapacity
public meta import CSLibExt.Computability.Machines.ConstantWeightWriteOnceTapeCapacity

open Finset LayerWrite
example : Fits (univ : Finset (Fin 4)) 1 2 1 :=
  (capacity _ _ _ _ (by decide) (by decide)).2 (by decide)
example : ¬Fits (univ : Finset (Fin 4)) 1 2 2 := by
  rw [capacity _ _ _ _ (by decide) (by decide)]; decide
