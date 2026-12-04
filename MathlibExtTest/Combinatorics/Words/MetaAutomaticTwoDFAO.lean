/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Words.MetaAutomaticTwoDFAO

open MetaMathlibExt

private def dfaoOutput (n : ℕ) : Bool :=
  decide (((Nat.digits 4 n).reverse.foldl
    (fun q d => ([[0, 1, 3, 2], [2, 3, 1, 0], [3, 2, 0, 1], [1, 0, 2, 3]].getD q []).getD d 0)
    0) % 2 = 1)

-- Compare the empty input at zero and all one- and two-digit inputs with the sequence values.
example : (List.range 16).map dfaoOutput = (List.range 16).map metaAutomaticTwo := by
  rw [metaAutomaticTwo_small]
  decide

-- The digits of six are read as `12`, which reaches an odd state; `21` would not.
example : metaAutomaticTwo 6 = true := by
  rw [metaAutomaticTwo_dfao]
  decide
