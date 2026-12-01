/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SierpinskiRieselRepdigits
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.GeomSum

/-!
# Geometric sums for repunits

For any natural base `b ≥ 2` and natural length `t`, the base-`b` repunit `repstring b 1 0 t`
is the sum of the first `t` powers of `b`, starting at `b ^ 0`, and is at least `t`.

## References

* The proofs of `repunit_eq_sum` and `repunit_ge_length` were moved unchanged from
  `MathlibExt.NumberTheory.SierpinskiRieselRepdigitsInfiniteRieselRepunitsModTwoPow64SubOne`.
-/

namespace MetaMathlibExt

/-- **Geometric sum for a repunit.** For a natural base $b \ge 2$ and any natural length $t$,
`repstring b 1 0 t` is the sum of $b^i$ over $0 \le i < t$. -/
public theorem _root_.MetaMathlibExt.repunit_eq_sum {b t : ℕ} (hb2 : 2 ≤ b) :
    repstring b 1 0 t = ∑ i ∈ Finset.range t, b ^ i := by
  simp only [repstring, Nat.digits_of_lt b 1 (by decide) (by omega),
    List.length_singleton, zero_add, one_mul, pow_one]
  exact (Nat.geomSum_eq hb2 t).symm

/-- **A repunit is at least its length.** For a natural base $b \ge 2$ and any natural length $t$,
we have $t \le \operatorname{repstring}(b, 1, 0, t)$. -/
public theorem _root_.MetaMathlibExt.repunit_ge_length {b t : ℕ} (hb2 : 2 ≤ b) :
    t ≤ repstring b 1 0 t := by
  rw [repunit_eq_sum hb2]
  calc t = ∑ i ∈ Finset.range t, 1 := by simp [Finset.sum_const, Finset.card_range]
    _ ≤ ∑ i ∈ Finset.range t, b ^ i :=
      Finset.sum_le_sum (fun i _ => Nat.one_le_pow i b (by omega))

end MetaMathlibExt
