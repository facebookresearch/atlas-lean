/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Ring.GeomSum
public import MathlibExt.NumberTheory.SierpinskiRieselRepdigits

/-!
# Geometric sums for repstrings

If the place-value multiplier of a block is at least two, a repstring is the block value times
an integral geometric sum. This lets one compute with a repstring without natural-number division.

## References

* Chris Bispels, Matthew Cohen, Joshua Harrington, Joshua Lowrance, Kaelyn Pontes, Leif Schaumann
  and Tony W. H. Wong, *On Sierpiński and Riesel Repdigits and Repintegers*, INTEGERS 26 (2026),
  Article A12, Section 4 (p. 9). https://math.colgate.edu/~integers/aa12/aa12.pdf
-/

namespace MetaMathlibExt

/-- **Repstrings as geometric sums.** If the place-value multiplier $B=b^{z+\ell}$ is at least
$2$, where $\ell$ is the number of base-$b$ digits of $k$, the repstring is
$k\sum_{i=0}^{t-1} B^i$. -/
public theorem repstring_eq_mul_geomSum {b k z t : ℕ}
    (hB : 2 ≤ b ^ (z + (Nat.digits b k).length)) :
    repstring b k z t = k * ∑ i ∈ Finset.range t, (b ^ (z + (Nat.digits b k).length)) ^ i := by
  rw [Nat.geomSum_eq hB t]
  simp only [repstring, pow_mul]
  exact Nat.mul_div_assoc _ (Nat.sub_one_dvd_pow_sub_one _ _)

end MetaMathlibExt
