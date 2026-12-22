/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.ScanCapReversalAudience
import Mathlib.Tactic

open MathlibExt.GameTheory.ScanCapReversalAudience

example : scans ![0, 3, 0, 3, 0] 3=15 := by norm_num [scans]
