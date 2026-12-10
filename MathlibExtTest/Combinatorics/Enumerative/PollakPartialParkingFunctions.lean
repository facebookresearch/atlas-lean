/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.PollakPartialParkingFunctions
import Mathlib.Data.Fin.VecNotation

/-! # Tests for the per-car results of linear probing without wrap-around -/

open MetaMathlibExt.PollakPartialParking

-- Two cells, both cars preferring cell 0: the second car takes cell 1.
example : linTake 2 2 ![0, 0] 1 (by decide) = some 1 := by decide

theorem success_zero_zero : LinSuccess 2 2 ![0, 0] := by
  unfold LinSuccess
  decide

example : linAssign 2 2 ![0, 0] success_zero_zero 1 = 1 :=
  Option.some_inj.mp ((linAssign_spec 2 2 ![0, 0] success_zero_zero 1).symm.trans (by decide))

-- Both cars preferring cell 1: the first takes it, and the second finds no cell at or after its
-- address, although cell 0 is free.
example : linTake 2 2 ![1, 1] 0 (by decide) = some 1 := by decide

example : linTake 2 2 ![1, 1] 1 (by decide) = none := by decide

example : ¬ LinSuccess 2 2 ![1, 1] := by
  unfold LinSuccess
  decide
