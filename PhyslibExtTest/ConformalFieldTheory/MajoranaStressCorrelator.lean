/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.ConformalFieldTheory.MajoranaStressCorrelator
import Mathlib.Tactic.NormNum

/-! Diagnostics for the Majorana kernel and stress point splitting. -/

open ConformalFieldTheory.Majorana

example : fermionContraction 2 0 = (1 / 2 : ℂ) := by
  norm_num [fermionContraction]
