/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.TwoEditGrammarYieldInteraction
public meta import CSLibExt.Computability.Languages.TwoEditGrammarYieldInteraction

open YieldEdit
#guard amount (fun i _ => if i=2 then 2 else 1) (fun i => if i=0 then 1 else 0) 2 == 4
