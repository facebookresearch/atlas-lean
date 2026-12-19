/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Circuit.AlternatingFormulaLevels
public meta import CSLibExt.Computability.Circuit.AlternatingFormulaLevels

open AlternatingLevels

private def f : Formula := .neg (.gate true 2 (fun i => if i = 0 then .atom 0 else .neg (.atom 1)))
#guard !(run (fun _ => false) (compile 3 (.gate false 0 Fin.elim0) false))
#guard run (fun _ => false) (compile 3 (.gate true 0 Fin.elim0) false)
-- Outside `Fits`, the empty AND at budget zero falls back to the positive literal `0`.
#guard !(run (fun _ => false) (compile 0 (.gate true 0 Fin.elim0) false))
#guard run (fun _ => true) (compile 3 f false)
#guard !(run (fun i => i == 0) (compile 3 f false))
#guard run (fun i => i == 0) (compile 3 f true)
example (v : Nat → Bool) (d : Nat) (x : Formula) (h : Fits d x) :
    run v (compile d x false) = value v x := by simpa using correct v d x false h
