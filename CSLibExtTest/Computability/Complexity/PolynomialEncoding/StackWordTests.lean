/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Complexity.PolynomialEncoding.BinarySucc
import CSLibExt.Computability.Complexity.PolynomialEncoding.OrderedEnumeration
import CSLibExt.Computability.Complexity.PolynomialEncoding.StackCountMatches
import CSLibExt.Computability.Complexity.PolynomialEncoding.StackFrames
import CSLibExt.Computability.Complexity.PolynomialEncoding.StackLookup
import CSLibExt.Computability.Complexity.PolynomialEncoding.StackWords
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryArithmetic

open Function Computability MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program
open Cslib.Complexity.PolynomialEncoding StackWords StackProgram.Code.Partial

example : BinarySucc.incBits [true, true, false, true] = [false, false, true, true] := rfl
example : BinarySucc.incBits (encodeNat 7) = [false, false, false, true] := rfl

example : (OrderedEnumeration.bool.numbering true).val = 1 := rfl

example : (OrderedEnumeration.bool.sum (OrderedEnumeration.fin 1)).entries =
    [Sum.inl false, Sum.inl true, Sum.inr 0] := rfl

example : (OrderedEnumeration.bool.prod (OrderedEnumeration.fin 2)).entries =
    [(false, 0), (false, 1), (true, 0), (true, 1)] := rfl

example : ((OrderedEnumeration.bool.sigma fun b => OrderedEnumeration.fin
      (if b then 2 else 1)).entries.map fun p => (p.1, p.2.val)) =
    [(false, 0), (true, 0), (true, 1)] := rfl

example : ((OrderedEnumeration.bool.filter (· = true)).entries.map Subtype.val) = [true] := rfl

private def words (k : Fin 4) : List Bool :=
  if k = 0 then [true, false] else if k = 1 then [false] else []

example : Works (move (0 : Fin 4) 1) 3 words
    (some ((), setTwo words 0 1 [] [false, true, false])) :=
  move_run 0 1 (by decide) words

example : Works (copy (0 : Fin 4) 1 2) 6 words (some ((), update words 1 [true, false, false])) :=
  copy_run 0 1 2 (by decide) (by decide) (by decide) words rfl

example : Works (frame (0 : Fin 4) 1) 3 words
    (some ((), setTwo words 0 1 [] ((delimit [true, false]).reverse ++ [false]))) :=
  frame_run 0 1 (by decide) words

example : Works (equalWord (0 : Fin 4) 1 2 3) 9 words (some (false, words)) :=
  equalWord_run 0 1 2 3 (by constructor <;> decide) words rfl rfl

private def frames : Store (Fin 4) :=
  update words 0 (delimit [false, true] ++ delimit [])

example : Works (splitFrame (0 : Fin 4) 1 2) ((frames 0).length + 2) frames
    (some ((), setTwo frames 0 1 (delimit []) [false, true, false])) :=
  splitFrame_run 0 1 2 (by decide) (by decide) (by decide) frames rfl

private def malformed : Store (Fin 4) := update words 0 [true]

example : Works (splitFrame (0 : Fin 4) 1 2) 3 malformed none :=
  splitFrame_run 0 1 2 (by decide) (by decide) (by decide) malformed rfl

private def carryInput : Store (Fin 4) := fun k => if k = 0 then [true, true] else []

example : Works (bump (0 : Fin 4) 2) 6 carryInput
    (some ((), update carryInput 0 [false, false, true])) :=
  bump_run 0 2 (by decide) carryInput rfl

private def rows : List (List Bool) := [[], [true], [true]]

private def countStore (k : Fin 7) : List Bool :=
  if k = 0 then rows.flatMap delimit else if k = 4 then [true] else []

example : ∃ T, Works (countFramedMatches (Embedding.refl (Fin 7))) 188 countStore
    (some ((), T)) ∧ T 3 = [true, true] ∧ T 4 = [true] := by
  obtain ⟨T, h, _, _, _, hout, hquery, _, _, _⟩ :=
    countFramedMatches_run (Embedding.refl (Fin 7)) rows [true] countStore 7
      rfl (by decide) rfl rfl rfl rfl rfl rfl
  exact ⟨T, h, hout, hquery⟩

private def lookStore (needle : List Bool) (k : Fin 8) : List Bool :=
  if k = 0 then rows.flatMap delimit else if k = 1 then needle
  else if k = 6 then [true, true] else []

example : ∃ T, Works (lookupProgram (Embedding.refl (Fin 8))) 188 (lookStore [true])
    (some ((), T)) ∧ T 6 = [true, true, true] ∧ T 7 = [true] :=
  lookupProgram_run (Embedding.refl (Fin 8)) (lookStore [true]) rows [true] 2 7
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by decide)

example : ∃ T, Works (lookupProgram (Embedding.refl (Fin 8))) 188 (lookStore [false])
    (some ((), T)) ∧ T 6 = [true, true, true, true, true] ∧ T 7 = [] :=
  lookupProgram_run (Embedding.refl (Fin 8)) (lookStore [false]) rows [false] 2 7
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by decide)

private def unary : Store (Fin 4) := fun k => if k = 0 then [true, true, true] else []

example : Works (unaryToBinary (Embedding.refl (Fin 4))) 32 unary
    (some ((), update unary 2 [true, true])) :=
  unaryToBinary_run (Embedding.refl (Fin 4)) unary 3 rfl rfl rfl rfl
