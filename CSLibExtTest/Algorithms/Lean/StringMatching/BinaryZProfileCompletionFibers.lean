/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.StringMatching.BinaryZProfileCompletionFibers
public meta import CSLibExt.Algorithms.Lean.StringMatching.BinaryZProfileCompletionFibers

open ZFiber
private def w (i : Fin 3) := decide (i.val=1)
#guard profile w 0 == 3
#guard profile w 1 == 0
#guard profile w 2 == 1
example : profile (fun i : Fin 3 => !(w i))=profile w := (full w _).2 (Or.inr rfl)
#guard (List.range 8).countP
  (fun m => profile (fun i : Fin 3 => m.testBit i.val) 2 == profile w 2) == 4
