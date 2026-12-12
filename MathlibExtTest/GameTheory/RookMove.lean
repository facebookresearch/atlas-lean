/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.RookMove

open MathlibExt.GameTheory.RookMove MetaMathlibExt.SpragueGrundy

example : Equiv (game 6 11) (nimHeap 13) := (position_value 6 11).1

example : IsP (game 4 4) (game 4 4).start := (position_value 4 4).2.mpr rfl

example : ¬ IsP (game 4 3) (game 4 3).start := fun h => (by decide : 4 ≠ 3) ((position_value 4 3).2.mp h)
