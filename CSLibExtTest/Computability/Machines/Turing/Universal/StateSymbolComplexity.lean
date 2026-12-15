/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Machines.Turing.Universal.StateSymbolComplexity
import Mathlib.Tactic.NormNum

/-!
# Tests for the state-symbol classes and their universality notions

The blank-background tape is blank off the written word, and a periodic tape repeats its
backgrounds on both sides. A one-state, two-symbol machine writes, moves and halts, and the
window read to the right of the head shows what it wrote.
-/

namespace CSLibExtTest.Computability.Turing.StateSymbol

open Cslib.Turing.Universal.StateSymbol

/-- On the finitely initialized tape the written word sits at the cells `0, …, |w| - 1`. -/
example : tapeOf (0 : Fin 2) [] [1, 0] [] 0 = 1 := by decide

/-- Off the written word the finitely initialized tape is blank, to the left. -/
example : tapeOf (0 : Fin 2) [] [1, 0] [] (-1) = 0 := by decide

/-- Off the written word the finitely initialized tape is blank, to the right. -/
example : tapeOf (0 : Fin 2) [] [1, 0] [] 2 = 0 := by decide

/-- A periodic left background repeats, its last letter in the cell `-1`. -/
example : tapeOf (0 : Fin 2) [1] [0] [1] (-3) = 1 := by decide

/-- A periodic right background repeats from the cell after the written word. -/
example : tapeOf (0 : Fin 2) [1] [0] [1] 5 = 1 := by decide

/-- A machine of `TM(1, 2)`: in its only state it writes `1` over the blank and moves right,
and halts on reading `1`. -/
def writeOne : Machine 1 2 where
  blank := 0
  start := 0
  trans := fun _ a => if a = 0 then some (0, 1, Turing.Dir.right) else none

/-- One step writes `1` in the scanned cell and moves the head right. -/
example :
    (writeOne.step (initialConfig writeOne [] [] [])).map (fun C => (C.head, C.tape 0))
      = some ((1 : ℤ), (1 : Fin 2)) := by
  decide

/-- Started on the blank tape, the machine writes `1`, moves right, reads a blank, writes `1`
again: after two steps the head has moved twice and both cells carry `1`. -/
example :
    (writeOne.run (initialConfig writeOne [] [] []) 2).map
        (fun C => (C.head, C.tape 0, C.tape 1)) = some ((2 : ℤ), (1 : Fin 2), (1 : Fin 2)) := by
  decide

/-- The window read to the right of the head shows the cells from the head onwards. -/
example :
    Machine.readRight
      ({ state := 0, head := 0, tape := tapeOf (0 : Fin 2) [] [1, 0, 1] [] } : Config 1 2) 3
      = [1, 0, 1] := by
  decide

/-- The explicit halting transition is a local convention. -/
example : IsLocalConvention fun D : Config 1 2 => writeOne.step D = none :=
  isLocalConvention_step_eq_none writeOne

/-- A configuration whose tape is blank from the head onwards has empty content under a decoding
map that drops trailing blanks, and the same value is required of every covering window. -/
example :
    DecodesContent (0 : Fin 2) (fun w => (w.dropWhile (· = 0)).map (fun a => (a : ℕ)))
      ({ state := 0, head := 0, tape := fun _ => 0 } : Config 1 2) [] := by
  refine ⟨⟨0, fun j _ => rfl⟩, fun ℓ _ => ?_⟩
  induction ℓ with
  | zero => rfl
  | succ k ih =>
    simp only [Machine.readRight, List.range_succ] at ih ⊢
    simp

end CSLibExtTest.Computability.Turing.StateSymbol
