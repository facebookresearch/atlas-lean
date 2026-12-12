/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.MealyReachableLetterInverse
public meta import CSLibExt.Computability.Automata.MealyReachableLetterInverse

open MealyUndo
#guard decode [false,true] (fun _ b => b) (fun q b => xor q b) false [true,false] ==
  some [true,true]
#guard decode [false] (fun _ _ => ()) (fun _ b => b) () [true] == none
