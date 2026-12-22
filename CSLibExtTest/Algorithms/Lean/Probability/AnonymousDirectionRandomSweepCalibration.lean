/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Probability.AnonymousDirectionRandomSweepCalibration
public meta import CSLibExt.Algorithms.Lean.Probability.AnonymousDirectionRandomSweepCalibration

open SweepMean
#guard spans [1/2,1/2] == [3/4,1/2,0]
#guard rates [3/4,1/2] == [1/2,1/2]
-- The two directions have different rates yet exactly the same mean positions.
#guard drift 0 (spans [1/2,1/2]).dropLast == drift 0 (spans [2/7,3/4]).dropLast.reverse
