/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.StackCappedParseOrientationCost
public meta import CSLibExt.Computability.Languages.StackCappedParseOrientationCost

open StackCap Tree
private def t := fork 7 leaf (fork 3 leaf leaf)
#guard best t 2 == some 7
#guard best t 3 == some 0
#guard best t 1 == none
#guard best leaf 0 == none
#guard best (fork 0 leaf (fork 3 leaf leaf)) 2 == some 0
example : ∃ p : Plan t,(profile p).1≤2 ∧ (profile p).2≤7 :=
  (optimum _ _ _).2 ⟨7,by decide,le_rfl⟩
