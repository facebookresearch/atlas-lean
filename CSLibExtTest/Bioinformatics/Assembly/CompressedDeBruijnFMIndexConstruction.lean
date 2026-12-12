/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Assembly.CompressedDeBruijnFMIndexConstruction

@[expose] public section

namespace Cslib.Bioinformatics.Assembly.CompressedDeBruijnFMIndexConstructionTest

open Cslib.Bioinformatics.Assembly.CompressedDeBruijnFMIndexConstruction

example : spellLabels 1 [[0, 1], [1, 2], [2, 3]] = [0, 1, 2, 3] := rfl

example : nextVisits [0, 1, 0, 2] 0 = [1, 2] := rfl

example : recordAt [] 7 = emptyRecord := rfl

example : explicitEdgeCount
    { nodes :=
        [{ label := [0], positions := [0], successors := [1, 2] },
         { label := [1], positions := [1], successors := [2] },
         { label := [2], positions := [2], successors := [] }],
      walk := [0, 1, 2] } = 3 := rfl

example : alphabetLog (Fin 4) = 2 := rfl

private def readFirst : FMIndexProgram (Fin 4) (Option (WithBot (Fin 4))) :=
  .query (.symbol 0) fun answer =>
    match answer with
    | .symbol value => .pure value
    | _ => .pure none

example :
    (FMIndexProgram.run ([⊥, (0 : Fin 4)] : List (WithBot (Fin 4))) readFirst).ret = some ⊥ :=
  rfl

example :
    (FMIndexProgram.run ([⊥, (0 : Fin 4)] : List (WithBot (Fin 4))) readFirst).time = 2 :=
  rfl

example :
    (FMIndexProgram.run ([⊥] : List (WithBot (Fin 4)))
      (FMIndexProgram.pure 7)).time = 0 :=
  rfl

end Cslib.Bioinformatics.Assembly.CompressedDeBruijnFMIndexConstructionTest
