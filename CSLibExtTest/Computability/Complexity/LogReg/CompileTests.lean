/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.LogReg.Compile

/-! Checks for the machine combinators and the compiler of core programs. -/

namespace Cslib.Complexity.LogReg

/-- The machine of the core program `while r₀ = 0 do inc r₀`, run on the input `[true]` from
`r₀ = 0` with bound `2`, halts with `r₀ = 1` and its head within `[-3, 3]`. -/
example : TM.Runs (Core.Stmt.loop (.not (.nz 0)) (.inc 0) : Core.Stmt 1).toTM [true] 1
    (fun _ => 0) 1 (Function.update (fun _ => 0) 0 1) (Nat.size 2 + 1) :=
  Core.Exec.runs (.loopTrue (by decide) (.inc (by decide)) (.loopFalse (by decide)))

#print axioms TM.Runs.seq
#print axioms TM.Runs.ite_true
#print axioms TM.Runs.while_true
#print axioms TM.runs_extendTapes
#print axioms Core.Exec.runs

end Cslib.Complexity.LogReg
