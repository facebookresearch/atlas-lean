/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.ContextFree.NeutralTernaryGrammar
public meta import CSLibExt.Computability.Languages.ContextFree.NeutralTernaryGrammar

open NeutralGrammar
example : Generates [some true,none,some false,none] :=
  .wrap true (.neutral .nil) (.neutral .nil)
example : ¬Generates [some true,some true,some true] := (characterize []).2
