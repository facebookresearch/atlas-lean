/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Probability.ExpressLanePrefixMeanCalibration
public meta import CSLibExt.Algorithms.Lean.Probability.ExpressLanePrefixMeanCalibration

open ExpressMean
#guard stats (fun _ => 1/2) 2 == (1,3/4)
