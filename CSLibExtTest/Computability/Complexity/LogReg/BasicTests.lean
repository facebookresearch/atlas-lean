/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.LogReg.Basic
public import CSLibExt.Computability.Complexity.LogReg.Core

/-! Checks for the log-space register language and its core language. -/

namespace Cslib.Complexity.LogReg

open Function

/-- The input symbols are coded `0`, `1` and `2`. -/
example : sym [false, true] 0 = 0 ∧ sym [false, true] 1 = 1 ∧ sym [false, true] 2 = 2 := by
  decide

/-- Halving a symbol tells the bit `true` at position `1` from the end marker at position `2`. -/
example : (if sym [false, true] 1 / 2 = 0 then sym [false, true] 1 else 0) = 1 ∧
    (if sym [false, true] 2 / 2 = 0 then sym [false, true] 2 else 0) = 0 :=
  ⟨sym_bit _ _, sym_bit _ _⟩

/-- A one-statement program: `r₀ := |x|`. -/
example : Exec [true, true] 3 (.prim (.len (0 : Fin 1))) (fun _ => 0) (fun _ => 2) := by
  have h : (fun _ : Fin 1 => 2) = (Prim.len (0 : Fin 1)).apply [true, true] (fun _ => 0) := by
    funext i; rw [Fin.fin_one_eq_zero i]; rfl
  rw [h]
  exact .prim (fun _ => by decide) (fun i => by rw [Fin.fin_one_eq_zero i]; decide)

#print axioms Exec.det
#print axioms Exec.bdd_left
#print axioms sym_bit

end Cslib.Complexity.LogReg
