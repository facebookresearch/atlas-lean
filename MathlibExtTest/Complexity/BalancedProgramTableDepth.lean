/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.BalancedProgramTableDepth
public meta import MathlibExt.Complexity.BalancedProgramTableDepth

open LayerTables
private def negBit (_ : Unit) (p : Fin 1 → Bool) := fun i => !p i
#guard eval (entry 1 [negBit] 1 0 (fun _ => false) (fun _ => true)) ()
#guard !(eval (entry 1 [negBit,negBit] 1 0 (fun _ => false) (fun _ => true)) ())
