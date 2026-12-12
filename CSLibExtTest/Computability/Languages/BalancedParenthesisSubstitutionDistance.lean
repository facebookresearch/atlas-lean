/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.BalancedParenthesisSubstitutionDistance
public meta import CSLibExt.Computability.Languages.BalancedParenthesisSubstitutionDistance

open BracketFlip
#guard debt [false,true] == (1,1)
#guard flips [false,true] [true,false] == 2
#guard scan 0 [true,true,false,false] == some 0
#guard debt [false,false,true,true] == (2,2)
example : IsLeast {k | ∃ y : List Bool,y.length=4 ∧ scan 0 y=some 0 ∧
    flips [false,false,true,true] y=k} 2 :=
  (repair [false,false,true,true]).2 (by decide)
example : ¬∃ y : List Bool,y.length=3 ∧ scan 0 y=some 0 := by
  intro h; exact (by decide : 3%2≠0) ((repair [true,false,true]).1.1 h)
