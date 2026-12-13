/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Probability.OneReaderMirroredScanReflections
public meta import CSLibExt.Algorithms.Lean.Probability.OneReaderMirroredScanReflections

import Mathlib.Tactic
open ScanMirror
example : read (1/3) (1/12) (1/2) (1/3)=read (1/3) (1/12) (2/3) (1/4) ∧
    twice (1/3) (1/2) (1/3)≠twice (1/3) (2/3) (1/4) := by
  norm_num [ScanMirror.read,ScanMirror.twice]
