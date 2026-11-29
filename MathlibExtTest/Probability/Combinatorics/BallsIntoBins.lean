/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Combinatorics.BallsIntoBins

@[expose] public section

namespace MathlibExt.Probability.Combinatorics.BallsIntoBins

open Finset

#check @load
#check @maxLoad
#check @le_maxLoad_iff
#check @natCast_load_eq
#check @natCast_maxLoad_eq

example : load (fun _ : Fin 3 => (0 : Fin 3)) 0 = 3 := by decide
example : maxLoad (fun _ : Fin 3 => (0 : Fin 3)) = 3 := by decide
example : ∀ j : Fin 3, load (id : Fin 3 → Fin 3) j = 1 := by decide
example : maxLoad (id : Fin 3 → Fin 3) = 1 := by decide
example : (univ.filter (fun f : Fin 3 → Fin 3 => ∃ j, 2 ≤ load f j)).card = 21 := by
  decide
example : maxLoad (Fin.elim0 : Fin 0 → Fin 3) = 0 := by decide
example : (2 ≤ maxLoad (fun _ : Fin 3 => (0 : Fin 3))) ↔
    (∃ j : Fin 3, 2 ≤ load (fun _ : Fin 3 => (0 : Fin 3)) j) := by
  decide
example : (3 ≤ maxLoad (id : Fin 3 → Fin 3)) ↔
    (∃ j : Fin 3, 3 ≤ load (id : Fin 3 → Fin 3) j) := by
  decide
example : (2 ≤ maxLoad (fun _ : Fin 3 => (0 : Fin 3))) ↔
    (∃ j : Fin 3, 2 ≤ load (fun _ : Fin 3 => (0 : Fin 3)) j) :=
  le_maxLoad_iff (by decide) _
example : (3 ≤ maxLoad (id : Fin 3 → Fin 3)) ↔
    (∃ j : Fin 3, 3 ≤ load (id : Fin 3 → Fin 3) j) :=
  le_maxLoad_iff (by decide) _
example : 2 ≤ maxLoad (fun _ : Fin 3 => (0 : Fin 3)) := by decide
example : ¬3 ≤ maxLoad (id : Fin 3 → Fin 3) := by decide

end MathlibExt.Probability.Combinatorics.BallsIntoBins
