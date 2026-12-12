/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.ParseBarrierLeafTrafficDuality
public meta import CSLibExt.Computability.Languages.ParseBarrierLeafTrafficDuality

open BarrierFlow
private def t := Tree.fork 4 (.leaf 2) (.leaf 5)
#guard value t == 4
example : Nonempty (Flow t 3) := ((dual t).1 3).2 (by decide)
example : ¬Nonempty (Flow t 5) := fun h => (by decide : ¬5≤value t) (((dual t).1 5).1 h)
example : Nonempty (Cut t 4) := (dual t).2.1.1
example : Nonempty (Cut t 7) := ⟨.split (.leaf 2) (.leaf 5)⟩
