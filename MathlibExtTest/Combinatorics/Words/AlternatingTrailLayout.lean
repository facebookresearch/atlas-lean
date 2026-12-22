/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.Words.AlternatingTrailLayout

open AlternatingSelections

/-! # A crown has a tail block across the cut in its arc order -/

example : (Layout.crown 1 2 3 4 ([] : List (ℕ × ℕ))).tails = [[2, 3], [4, 1]] := rfl

example : (Layout.mFence 0 [] 1 : Layout ℕ).heads = [[0], [1]] := rfl
