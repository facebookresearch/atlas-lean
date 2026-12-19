/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Probability.CopyMaximumHiddenOrderCalibration
public meta import CSLibExt.Algorithms.Lean.Probability.CopyMaximumHiddenOrderCalibration

open MaxCopy
#guard curve (3/4) 0 (1/2) == curve (1/2) 1 (1/2)
#guard curve (3/4) 0 (1/3) != curve (1/2) 1 (1/3)
-- Three strictly ordered labels expose two distinct interior cuts and distinguish the mixtures.
#guard curve (3/4) 0 (2/3) != curve (1/2) 1 (2/3)
