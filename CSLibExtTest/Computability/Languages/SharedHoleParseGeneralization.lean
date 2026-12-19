/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.SharedHoleParseGeneralization
public meta import CSLibExt.Computability.Languages.SharedHoleParseGeneralization

open CommonParse
private def pair (n : Nat) : Tree Nat := .fork (.tip n) (.tip n)
#guard common (pair 1) (pair 2) ==
  Tree.fork (.tip (.inr (.tip 1,.tip 2))) (.tip (.inr (.tip 1,.tip 2)))
