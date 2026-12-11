/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.VectorZeroSumBooleanCornerBounds

open MetaMathlibExt Finset

example (v : Fin 5 → Fin 2 → ZMod 2) :
    ∃ S : Finset (Fin 5), S.card = 2 ∧ (∑ i ∈ S, v i) = 0 :=
  (vector_zero_sum_boolean_corner_bounds 2 2 (by decide) (by decide)).2.2 5 v (by decide)
