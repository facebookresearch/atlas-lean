/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.PathSupportUnaryArrowCenters
public meta import CSLibExt.Computability.Automata.PathSupportUnaryArrowCenters

open ArrowCenter
#guard (List.range 4).map (arrow 3) == [1,2,1,2]
