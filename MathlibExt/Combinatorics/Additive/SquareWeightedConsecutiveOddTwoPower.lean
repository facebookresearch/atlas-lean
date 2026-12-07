/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.SquareWeightedZeroSum
import MathlibExt.Combinatorics.Additive.SquareWeightedOddTwoValuation

/-!
# Consecutive square-weighted zero sums modulo odd powers of two

For odd $r$, Theorem 23 follows by taking $n = 2^r$ in Corollary 24: the consecutive constant
is equal to two, hence at most two. Paul and Paul derive Corollary 24 from Theorem 23, but the
library proves the corollary directly as `squareSet_constants_odd_twoValuation`.

## References

* Krishnendu Paul and Shameek Paul, *Square-Weighted Zero-Sum Constants*, Journal of Integer
  Sequences 27 (2024), Article 24.6.6, pp. 1–16, Theorem 23 and Corollary 24 (p. 9).
-/

namespace MetaMathlibExt

/-- **Consecutive square-weighted constant of an odd power of two is at most two.** For every
odd natural number $r$, the consecutive $S(2^r)$-weighted zero-sum constant satisfies
$C_{S(2^r)} \le 2$, where $S(2^r)$ is the set of nonzero squares of $\mathbb{Z}/2^r\mathbb{Z}$.

Source: Krishnendu Paul and Shameek Paul, *Square-Weighted Zero-Sum Constants*, Journal of Integer
Sequences 27 (2024), Article 24.6.6, Theorem 23. -/
public theorem weightedConsecutiveConstant_squareSet_odd_twoPower_le_two (r : ℕ)
    (hrOdd : Odd r) :
    weightedConsecutiveConstant (2 ^ r) (squareSet (2 ^ r)) ≤ 2 :=
  (squareSet_constants_odd_twoValuation (2 ^ r) (pow_pos two_pos r)
    (Nat.even_pow.mpr ⟨even_two, hrOdd.pos.ne'⟩)
    (by rwa [Nat.factorization_pow_self Nat.prime_two])).2.2.le

end MetaMathlibExt
