/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.LogReg.ToCore

/-! Checks for the compiler of log-space register programs to the core language. -/

namespace Cslib.Complexity.LogReg

open Function ToCore

/-- The compiled program `r₀ := |x|` runs on the extended registers. -/
example : Core.Exec [true, true] 3 (Stmt.prim (.len (0 : Fin 1))).toCore 1
    (extRegs fun _ => 0) 1 (extRegs fun _ => 2) := by
  apply Exec.toCore
  have h : (fun _ : Fin 1 => 2) = (Prim.len (0 : Fin 1)).apply [true, true] (fun _ => 0) := by
    funext i; rw [Fin.fin_one_eq_zero i]; rfl
  rw [h]
  exact .prim (fun _ => by decide) (fun i => by rw [Fin.fin_one_eq_zero i]; decide)

#print axioms Exec.toCore

end Cslib.Complexity.LogReg
