/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BestAffineCorrectionToTwentyFourSquareCounts

import Mathlib

open MetaMathlibExt

example : ∃ e : ℚ, 0 < e := ⟨_, best_affine_correction_to_twenty_four_square_counts.1⟩
