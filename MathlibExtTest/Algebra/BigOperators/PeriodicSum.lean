/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.BigOperators.PeriodicSum
import Mathlib.Data.Nat.Periodic
import Mathlib.Tactic.NormNum

/-!
# Tests for `MathlibExt.Algebra.BigOperators.PeriodicSum`
-/

namespace MathlibExtTest.Algebra.BigOperators.PeriodicSum

open Finset

-- `t ↦ t % 3` is `3`-periodic: the window `{5, 6, 7}` has the same sum `3` as `{0, 1, 2}`.
example : ∑ t ∈ range 3, (t + 5) % 3 = ∑ t ∈ range 3, t % 3 :=
  (Nat.periodic_mod 3).sum_range_add 5

example : ∑ t ∈ range 3, t % 3 = 3 := by decide

-- A periodic sequence in a commutative monoid that is not a group: `ℕ`-valued with period `2`.
example (k : ℕ) : ∑ t ∈ range 2, (if (t + k) % 2 = 0 then 1 else 4) = 5 := by
  have hf : Function.Periodic (fun t : ℕ => if t % 2 = 0 then 1 else 4) 2 := fun t => by
    simp [Nat.add_mod_right]
  rw [hf.sum_range_add k]
  decide

-- With period `0` both sums are empty.
example (f : ℕ → ℤ) (k : ℕ) (hf : Function.Periodic f 0) :
    ∑ t ∈ range 0, f (t + k) = ∑ t ∈ range 0, f t :=
  hf.sum_range_add k

end MathlibExtTest.Algebra.BigOperators.PeriodicSum
