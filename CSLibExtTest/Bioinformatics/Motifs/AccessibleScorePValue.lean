/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.Motifs.AccessibleScorePValue

/-!
# Tests of the exact-P-value reduction

The comparison of two tails by cross multiplication, and the positivity of the two-letter
background.
-/

open Cslib.Bioinformatics.Motifs.PWM WantedExt.Biology.AccessibleScoreWanted

-- `1/3 < 1/2`: the tail at `t + 1` is below the tail at `t`.
example : pvPost ((1, 2), (1, 3)) = true := by
  rw [pvPost_eq]; decide

-- `1/2 < 1/2` fails.
example : pvPost ((1, 2), (2, 4)) = false := by
  rw [pvPost_eq]; decide

example : 0 < binaryBackground 1 2 true := binaryBackground_pos (by norm_num) (by norm_num) true

example : 0 < binaryBackground 1 3 false := binaryBackground_pos (by norm_num) (by norm_num) false

example (f : List Bool → ℕ × ℕ) (hf : MetaMathlibExt.ComplexityTheory.IsPolyTime f) :
    MetaMathlibExt.ComplexityTheory.IsPolyTime (accessibleViaPValue f) :=
  isPolyTime_accessibleViaPValue hf
