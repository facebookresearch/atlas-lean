/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Computability.CommunicationComplexity.DisjointnessRectangleSize

open MathlibExt.Computability.CommunicationComplexity

-- The full row side and the singleton empty column attain the bound.
example (n : ℕ) :
    (Finset.univ : Finset (Fin n → Bool)).card * ({fun _ => false} : Finset (Fin n → Bool)).card =
      2 ^ n := by simp

example (A B : Finset (Fin 0 → Bool)) : A.card * B.card ≤ 1 := by
  apply card_disjointness_rectangle_le
  simp [disjFn]
