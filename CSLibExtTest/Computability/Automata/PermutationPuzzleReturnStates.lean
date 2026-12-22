/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.PermutationPuzzleReturnStates
public meta import CSLibExt.Computability.Automata.PermutationPuzzleReturnStates

open ReturnPuzzle
private def toggle : Bool → Equiv.Perm Bool :=
  fun b => if b then Equiv.swap false true else Equiv.refl Bool
example : (machine toggle false).eval [true,false,true]=false := by decide
example : (machine toggle false).eval [true]=true := by decide
