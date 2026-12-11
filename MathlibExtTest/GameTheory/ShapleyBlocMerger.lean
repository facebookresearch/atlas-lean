/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ShapleyBlocMerger
import Mathlib.Tactic

open Finset MathlibExt.GameTheory.ShapleyBlocMerger

-- Two bloc members and one outsider share a unit; the bloc goes from two thirds to one half.
example : (2 : ℝ) / (2 + 1) - 1 / (1 + 1)=1 / 6 := by norm_num
example : (2 : ℝ) / (2 + 0) - 1 / (1 + 0)=0 := by norm_num
