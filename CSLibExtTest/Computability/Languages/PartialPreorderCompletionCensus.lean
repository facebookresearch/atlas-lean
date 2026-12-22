/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.PartialPreorderCompletionCensus
public meta import CSLibExt.Computability.Languages.PartialPreorderCompletionCensus

open PreorderFill
#guard ways (List.replicate 5 {false,true}) 1 0 == 2
#guard ways [{false},{true}] 1 1 == 0
#guard ways [{true},{false},{false}] 1 0 == 1
