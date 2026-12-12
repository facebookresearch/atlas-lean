/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.SingleStrokeTapeColorObstruction
public meta import CSLibExt.Computability.Machines.SingleStrokeTapeColorObstruction

open StrokeOrder
private def alternating (i : Fin 4) : Bool := i.val%2=1
example : ¬∃ t,Function.Injective t ∧ Prints alternating t := by
  intro h; apply (printable alternating).2.1 h; exact ⟨0,1,2,3,by decide⟩
