/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.MarkedParseForkFrontierFibers
public meta import CSLibExt.Computability.Languages.MarkedParseForkFrontierFibers

open ForkDemand
private def split := Tree.fork true .tip .tip
#guard frontier (.fork false split split) == none
#guard frontier (.fork true (.fork false .tip .tip) split) == some [2,1,1]
