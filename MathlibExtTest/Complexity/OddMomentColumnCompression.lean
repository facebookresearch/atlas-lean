/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.OddMomentColumnCompression
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity.SmallBias Finset
open scoped BigOperators

open Matrix

example : ∃ H : Matrix (Fin 7) (Fin 8) (ZMod 2), ∀ S : Finset (Fin 8),
    S.Nonempty → S.card ≤ 4 → (∑ j ∈ S, H.col j) ≠ 0 :=
  odd_moment_column_compression 3 4 (by decide)
