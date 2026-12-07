/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.RectangularTorusReflectionOdd

open MetaMathlibExt

private def swapDesigns : Equiv.Perm Bool := Equiv.swap false true

-- For every horizontal shift, vertical shift 0 leaves a column fixed, so with the
-- design swap there are no fixed assignments. Vertical shift 1 gives three pairs,
-- hence eight assignments. Enumerate all 64 maps at each shift to check the counts.
example : ∀ a : ZMod 3, ∀ b : ZMod 2,
    Fintype.card {F : ZMod 3 × ZMod 2 → Bool //
      ∀ c, F (-1 - c.1 - a, c.2 + b) = swapDesigns (F c)} = (if b = 0 then 0 else 8) := by
  decide

example : torusShiftSum 3 2 (cellF 3 2) swapDesigns = 24 := by
  rw [torusShiftSum_cellF_eq_sum_card]
  decide

-- Compute the divisor expression separately, using the design fixed sets for the
-- two powers directly, rather than reducing the imported tile-count wrapper.
example : 3 * ∑ c ∈ Nat.divisors 2, Nat.totient c *
    Fintype.card Bool ^ ((3 - 1) * 2 / Nat.lcm 2 c) *
      Fintype.card {t : Bool // (swapDesigns ^ c) t = t} ^ (2 / c) = 24 := by
  decide

example : torusShiftSum 3 2 (cellF 3 2) swapDesigns =
    3 * ∑ c ∈ Nat.divisors 2, Nat.totient c * Fintype.card Bool ^ ((3 - 1) * 2 / Nat.lcm 2 c) *
      tileFixedCount swapDesigns c ^ (2 / c) :=
  rectangularTorus_f_odd 3 2 swapDesigns (by rw [swapDesigns, sq, Equiv.swap_mul_self]) (by decide)
