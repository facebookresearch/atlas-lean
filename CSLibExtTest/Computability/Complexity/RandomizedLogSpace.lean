/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.RandomizedLogSpace

open Turing Cslib.Complexity.Classes

-- One unbiased bit selects the output; later coins cannot change a halted branch.
private def toss (b : Bool) (_ : Unit) (_ : Option Bool) (_ : Fin 0 → Option Bool) :
    Action 0 Bool Unit := ⟨0, Fin.elim0, some b, none⟩

example (x : List Bool) (r : ℕ → Bool) :
    (coinRun () toss x r 2).output = [r 0] := by
  rfl
