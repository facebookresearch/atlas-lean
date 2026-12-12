/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.PredictionBudgetTreeLeafCapacity
public meta import MathlibExt.Complexity.PredictionBudgetTreeLeafCapacity

open WrongTurns
#guard (stats (extremal 4 2)).2.2 == 11
#guard admitted 3 0 (extremal 3 3) == 1
#guard admitted 0 3 (.fork .leaf .leaf) == 0
#guard (stats (extremal 3 7)).2.2 == 8
#guard (stats (extremal 6 0)).2.2 == 1
