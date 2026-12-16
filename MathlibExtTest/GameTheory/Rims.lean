/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Rims

open MathlibExt.GameTheory.Rims MetaMathlibExt.SpragueGrundy

-- Two equal piles are losing even when a move may split a pile; a lone nonzero pile is winning.
example : IsP (heapGame true [4, 4]) (heapGame true [4, 4]).start :=
  (rims_isP_iff _).2 (by decide)

example : ¬ IsP (heapGame false [0, 4]) (heapGame false [0, 4]).start := by
  rw [← rims_iff_nim, rims_isP_iff]
  decide
