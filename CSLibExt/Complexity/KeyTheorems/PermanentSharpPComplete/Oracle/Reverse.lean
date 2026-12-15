/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Computability.Complexity
public import MathlibExt.Computability.TuringMachine.BitOps
import CSLibExt.Computability.Complexity.Host

/-!
# Reversing a bit list in polynomial time

A component with two stacks that moves the input, bit by bit, onto the output stack: the output
is the input reversed. The reduction host turns it into a polynomial-time machine for
`List.reverse` on bit lists in the canonical encodings.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Oracle

open Turing Function MetaMathlibExt.TM2Program

-- **The reversal component.** Two stacks indexed by `Bool`, input `false` and output `true`, and
-- two labels: at label `false` one bit-moving pass from the input to the output, then label `true`,
-- which halts.
def reverseProg : Bool → TM2.Stmt (fun _ : Bool => Bool) Bool Bool
  | false => moveB false true some id false true
  | true => .halt

private abbrev reverseComp : Cslib.Complexity.Host.Comp where
  K := Bool
  Γ := fun _ => Bool
  L := Bool
  prog := reverseProg
  ks := [false, true]
  ks_nodup := by decide
  mem_ks k := by cases k <;> decide

/-- **Reversal is polynomial-time.** Reversing a list of booleans is polynomial-time computable
for the canonical encodings. -/
theorem isPolyTime_reverse :
    MetaMathlibExt.ComplexityTheory.IsPolyTime (List.reverse : List Bool → List Bool) := by
  apply Cslib.Complexity.Host.isPolyTime_reduction (c := reverseComp) (cX := false) (cO := true)
    (gX := id) (start := false) (done := true) (Equiv.refl Bool) List.reverse
    (Polynomial.X + Polynomial.C 1) rfl
  intro x
  obtain ⟨v, S, r, -, hout, -⟩ := moveB_run (M := reverseProg) (a := false) (b := true)
    (d := some) (g := id) (self := false) (next := true) rfl (by decide) x (x.map id) [] false
    (update (fun _ => []) false (x.map id)) (by simp) (by simp [IsBitBlock]) rfl
  refine ⟨v, S, ⟨_, ?_, r⟩, ?_⟩
  · simp
  · rw [hout]
    simp

end MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Oracle
