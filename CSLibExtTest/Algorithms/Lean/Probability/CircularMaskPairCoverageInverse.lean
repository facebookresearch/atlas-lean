/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Probability.CircularMaskPairCoverageInverse
public meta import CSLibExt.Algorithms.Lean.Probability.CircularMaskPairCoverageInverse

open CircleCover
#guard kernel 7 3 1 == 2
#guard kernel 7 5 3 == 3
#guard kernel 7 7 4 == 7
