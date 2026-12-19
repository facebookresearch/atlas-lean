/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.RepeatedLabelTraversalFibers
public meta import CSLibExt.Computability.Languages.RepeatedLabelTraversalFibers

open TraversalFiber
#guard (trees [1,1,1] [1,1,1]).card == 5
#guard (trees [0,1,2] [1,0,2]).card == 1
#guard (trees [0,1] [0,0]).card == 0
#guard (trees ([] : List Nat) []).card == 1
