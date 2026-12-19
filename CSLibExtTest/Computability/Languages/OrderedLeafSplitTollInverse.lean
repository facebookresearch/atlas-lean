/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.OrderedLeafSplitTollInverse
public meta import CSLibExt.Computability.Languages.OrderedLeafSplitTollInverse

open SplitToll
#guard bill {(1,2),(2,3)} (fun _ => 4) 1 3 == 8
#guard bill {(1,2),(2,3)} (fun _ => 4) 0 2 == 8
