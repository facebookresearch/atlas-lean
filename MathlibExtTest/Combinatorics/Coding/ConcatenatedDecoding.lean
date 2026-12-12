/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Coding.ConcatenatedDecoding

open MathlibExt.Combinatorics.Coding.ConcatenatedDecoding

private def rep (b : Bool) (_ : Fin 3) := b
private def received (p : Fin 3 × Fin 3) := decide (p.1 = 0 ∧ p.2 ≠ 2)

-- Of the nine transmitted zeros, two errors occur in the same block. The inner
-- decision for that block is wrong; the two-stage decoder nevertheless recovers zero.
example : decode rep rep received = false := by
  have hsep : ∀ a b : Bool, a ≠ b → 3 ≤ hammingDist (rep a) (rep b) := by decide +kernel
  exact decode_eq_of_four_mul_distance_lt rep rep hsep hsep false received (by decide +kernel)
