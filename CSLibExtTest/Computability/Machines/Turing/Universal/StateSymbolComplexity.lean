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

The written part sits on both sides of the head, the backgrounds repeat, a one-state two-symbol
machine writes and moves, the explicit halting transition is a local convention, and the reading
of a halting configuration admits no decoding map that answers from the window's length.
-/

namespace CSLibExtTest.Computability.Machines.Turing.Universal.StateSymbol

open Cslib.Turing.Universal.StateSymbol

/-- The right half of the written part starts at the head. -/
example : tapeOf (0 : Fin 2) [] [] [1, 0] [] 0 = 1 := by decide

/-- The left half of the written part ends at the cell `-1`. -/
example : tapeOf (0 : Fin 2) [] [1, 0] [1] [] (-1) = 0 := by decide

/-- The left half starts at the cell `-|l|`. -/
example : tapeOf (0 : Fin 2) [] [1, 0] [1] [] (-2) = 1 := by decide

/-- Off the written part the finitely initialized tape is blank. -/
example : tapeOf (0 : Fin 2) [] [1] [1, 0] [] 2 = 0 := by decide

/-- A periodic left background repeats to the left of the written part. -/
example : tapeOf (0 : Fin 2) [1] [0] [0] [1] (-4) = 1 := by decide

/-- A periodic right background repeats to the right of the written part. -/
example : tapeOf (0 : Fin 2) [1] [0] [0] [1] 5 = 1 := by decide

/-- A machine of `TM(1, 2)`: in its only state it writes `1` over the blank and moves right,
and halts on reading `1`. -/
def writeOne : Machine 1 2 where
  blank := 0
  start := 0
  trans := fun _ a => if a = 0 then some (0, 1, Turing.Dir.right) else none

/-- One step writes `1` in the scanned cell and moves the head right. -/
example :
    (writeOne.step (initialConfig writeOne [] [] [] [])).map (fun C => (C.head, C.tape 0))
      = some ((1 : ℤ), (1 : Fin 2)) := by
  decide

/-- Started on the blank tape, the machine writes `1`, moves right, reads a blank and writes `1`
again: after two steps the head has moved twice and both cells carry `1`. -/
example :
    (writeOne.run (initialConfig writeOne [] [] [] []) 2).map
        (fun C => (C.head, C.tape 0, C.tape 1)) = some ((2 : ℤ), (1 : Fin 2), (1 : Fin 2)) := by
  decide

/-- The window read around the head shows the cells on both sides of it. -/
example :
    Machine.readWindow
      ({ state := 0, head := 0, tape := tapeOf (0 : Fin 2) [] [1] [0, 1] [] } : Config 1 2) 1
      = [1, 0, 1] := by
  decide

/-- The explicit halting transition is a local convention. -/
example : IsLocalConvention fun D : Config 1 2 => writeOne.step D = none :=
  isLocalConvention_step_eq_none writeOne

/-- A configuration that has changed nothing on a blank tape with an empty written part has no
content cell, so every window around the head decodes it. -/
example (d : List (Fin 2) → List ℕ) (out : List ℕ)
    (h : DecodesContent [] [] (tapeOf (0 : Fin 2) [] [] [] [])
      d ({ state := 0, head := 0, tape := tapeOf (0 : Fin 2) [] [] [] [] } : Config 1 2) out)
    (ℓ : ℕ) : d (Machine.readWindow
      ({ state := 0, head := 0, tape := tapeOf (0 : Fin 2) [] [] [] [] } : Config 1 2) ℓ)
        = out := by
  refine h.2 ℓ ?_
  rintro i (⟨hi, hi'⟩ | hi)
  · simp only [List.length_nil, Nat.cast_zero] at hi hi'
    omega
  · exact absurd rfl hi

/-- A decoding map that answers from the length of the window it is given decodes nothing: on
the configuration above, every window must decode alike, and the lengths `1` and `3` differ. -/
example (out : List ℕ) :
    ¬ DecodesContent [] [] (tapeOf (0 : Fin 2) [] [] [] []) (fun w => [w.length])
      ({ state := 0, head := 0, tape := tapeOf (0 : Fin 2) [] [] [] [] } : Config 1 2) out := by
  intro h
  have h0 : ([1] : List ℕ) = out := by
    refine h.2 0 ?_
    rintro i (⟨hi, hi'⟩ | hi)
    · simp only [List.length_nil, Nat.cast_zero] at hi hi'
      omega
    · exact absurd rfl hi
  have h1 : ([3] : List ℕ) = out := by
    refine h.2 1 ?_
    rintro i (⟨hi, hi'⟩ | hi)
    · simp only [List.length_nil, Nat.cast_zero] at hi hi'
      omega
    · exact absurd rfl hi
  rw [← h0] at h1
  simp at h1

end CSLibExtTest.Computability.Machines.Turing.Universal.StateSymbol
