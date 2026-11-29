/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Machines.TagSystem

/-! # Examples of tag system computations -/

namespace Cslib.TagSystemTest

open TagSystem

private abbrev Letter := Fin 5

private abbrev A : Letter := 0
private abbrev B : Letter := 1
private abbrev C : Letter := 2
private abbrev D : Letter := 3
private abbrev E : Letter := 4

private def cookTable (a : Letter) : List Letter := if a = A then [C, C, D, D] else []

private def cook := ordinary 2 (by decide) cookTable

-- Cook's example: the first, second, and first surviving letters are all different.
private theorem cookStep : cook.step [A, C, D, A, B, B, E] =
    some [D, A, B, B, E, C, C, D, D] := rfl

private theorem tooShort : cook.step [A] = none := rfl

private theorem exactlyTwo : cook.step [A, B] = some [C, C, D, D] := rfl

private theorem emptyAppendant : cook.step [B, A] = some [] := rfl

private theorem stoppedAfterDeletion : cook.run 2 [B, A] = none := rfl

private theorem deletionOneAndThree :
    (ordinary 1 (by decide) cookTable).step [A, B, C] = some [B, C, C, C, D, D] ∧
    (ordinary 3 (by decide) cookTable).step [A, B, C] = some [C, C, D, D] := ⟨rfl, rfl⟩

private def alternating := cyclic [true] [[false]]

-- The first N skips a nonempty word. The next Y uses phase one and wraps to zero.
private theorem skipAndWrap : alternating.run 1 (0, [false, true]) = some (1, [true]) ∧
    alternating.run 2 (0, [false, true]) = some (0, [false]) := ⟨rfl, rfl⟩

private theorem sameTapeDifferentPhase : alternating.step (0, [true]) = some (1, [true]) ∧
    alternating.step (1, [true]) = some (0, [false]) := ⟨rfl, rfl⟩

private theorem finalNo : alternating.step (1, [false]) = some (0, []) ∧
    alternating.step (0, []) = none := ⟨rfl, rfl⟩

private theorem singletonEmptyProgramWord :
    (cyclic [] []).run 1 (0, [true]) = some (0, []) ∧ (cyclic [] []).run 2 (0, [true]) = none :=
  ⟨rfl, rfl⟩

-- A two-letter instance of Cook's one-hot encoding. The second deleted letter encodes a Y
-- in the empty half of the program, so its own nonempty production must not be appended.
private def encode (w : List Bool) : List Bool :=
  w.flatMap fun b => if b then [false, true] else [true, false]

private def binaryTable : Bool → List Bool
  | false => [true]
  | true => [false, true]

private def binary := ordinary 2 (by decide) binaryTable
private def oneHot := cyclic (encode (binaryTable false)) [encode (binaryTable true), [], []]

private theorem oneHotBlock :
    binary.step [true, false, false] = some [false, false, true] ∧
    oneHot.run 4 (0, encode [true, false, false]) = some (0, encode [false, false, true]) :=
  ⟨rfl, rfl⟩

private theorem oneHotTrace : Relation.RelatesInSteps (fun s t => oneHot.step s = some t)
    (0, encode [true, false, false]) (0, encode [false, false, true]) 4 :=
  (oneHot.run_eq_some_iff _ _ _).mp oneHotBlock.2

end Cslib.TagSystemTest
