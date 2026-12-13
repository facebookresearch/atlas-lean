/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.LinearizedTapeCycleTrafficGauge
public meta import CSLibExt.Computability.Machines.LinearizedTapeCycleTrafficGauge

open SeamBill
#guard toll 7 0 1 3 == 2
#guard toll 7 2 1 3 == 5

-- Distinct nonnegative cycle traffic with the same seek bill at every seam.
example : ∀ s : Fin 8,3*toll 7 s 0 1+5*toll 7 s 1 3=3*toll 7 s 3 2+5*toll 7 s 2 0 := by
  decide
