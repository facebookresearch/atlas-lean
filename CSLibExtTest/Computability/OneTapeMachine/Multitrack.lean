/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.OneTapeMachine.Multitrack
import Mathlib.Tactic.FinCases

open CSLibExt.Computability.OneTapeMachine
open Multitrack

namespace CSLibExtTest.Computability.OneTapeMachine.Multitrack

private abbrev Alphabet (i : Fin 2) : Type := match i.val with
  | 0 => Bool
  | _ + 1 => Fin 3

private instance (i : Fin 2) : Inhabited (Alphabet i) :=
  Fin.cases (motive := fun j ↦ Inhabited (Alphabet j)) (inferInstanceAs (Inhabited Bool))
    (fun _ ↦ inferInstanceAs (Inhabited (Fin 3))) i

private instance (i : Fin 2) : Fintype (Alphabet i) :=
  Fin.cases (motive := fun j ↦ Fintype (Alphabet j)) (inferInstanceAs (Fintype Bool))
    (fun _ ↦ inferInstanceAs (Fintype (Fin 3))) i

private def column (b : Bool) (n : Fin 3) : (i : Fin 2) → Alphabet i := Fin.cases b (fun _ ↦ n)

-- Test a joint read, simultaneous writes of different types, and motion in both directions.
private def rule : Rule 1 Alphabet := fun p a ↦
  if p = 0 ∧ (a 0 : Bool) = true ∧ (a 1 : Fin 3) = 0 then (3, column false 2, .right)
  else if p = 3 ∧ (a 0 : Bool) = false ∧ (a 1 : Fin 3) = 1 then (1, column true 0, .left)
  else (2, column false 0, .stay)

private def start := ofWords 1 (Γ := Alphabet)
  (Fin.cases (motive := fun i ↦ List (Alphabet i)) [true, false, true]
    (fun _ ↦ ([0, 1] : List (Fin 3))))

example : (Multitrack.step rule start).state = 3 ∧ (Multitrack.step rule start).head = 1 ∧
    ((Multitrack.step rule start).tracks 0 0 : Bool) = false ∧
    ((Multitrack.step rule start).tracks 1 0 : Fin 3) = 2 := by decide

-- After two steps the head is back at zero. Cell 2 was never scanned; its shorter track is
-- already blank, while the other still has an input symbol.
example :
    let c := (CSLibExt.Computability.OneTapeMachine.step (compile rule))^[2] (encode rule start)
    c.state = 1 ∧ c.head = 0 ∧ c.tape 0 = columnCode (column false 2) ∧
      c.tape 1 = columnCode (column true 0) ∧ c.tape 2 = columnCode (column true 0) := by
  dsimp only
  rw [(Function.Semiconj.iterate_right (fun x ↦ (step_encode rule x).symm) 2 start).symm]
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩ <;> apply congrArg (columnCode (Γ := Alphabet)) <;>
    funext i <;> fin_cases i <;> rfl

-- All positions strictly to the left of an initial word carry the target blank.
example (words : (i : Fin 2) → List (Alphabet i)) :
    (encode rule (ofWords 1 words)).tape (-1) = 0 := by
  rw [encode_ofWords_tape, ite_eq_right (by decide)]
  rfl

-- A left move from zero is a genuine move to -1, not a crash. The rejecting configuration
-- then stays fixed, and the symbol written at zero is still present.
private def goLeft : Rule 1 Alphabet := fun _ _ ↦ (2, column true 1, .left)

example :
    let c := (CSLibExt.Computability.OneTapeMachine.step (compile goLeft))^[4] (encode goLeft start)
    c.state = 2 ∧ c.head = -1 ∧ c.tape 0 = columnCode (column true 1) := by
  dsimp only
  rw [(Function.Semiconj.iterate_right (fun x ↦ (step_encode goLeft x).symm) 4 start).symm]
  exact ⟨by decide, by decide, rfl⟩

-- The empty product has just its blank column, despite the three target symbols.
example : columnCode (Γ := fun _ : Fin 0 ↦ Bool) default = 0 := columnCode_blank

end CSLibExtTest.Computability.OneTapeMachine.Multitrack
