/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummands
import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummandsModFour

/-!
# Divisibility by four of odd designated-summand counts at `16n + 12`

The internal congruence `PD₂(4m) ≡ PD₂(m) (mod 4)` reduces the count at `16n + 12`
to the count at `4n + 3`, which vanishes modulo four.

Statements from James A. Sellers, *New Infinite Families of Congruences Modulo Powers of 2 for
2-Regular Partitions with Designated Summands*, INTEGERS 24 (2024), Article A16.
-/

namespace MetaMathlibExt

/-- **$\mathrm{PD}_2(16n + 12)$ is divisible by 4.** Write $\mathrm{PD}_2(m)$ for the number of
partitions of $m$ with designated summands in which every part is odd. For every natural number $n$,
$\mathrm{PD}_2(16n + 12) \equiv 0 \pmod 4$.

Source: James A. Sellers, *New Infinite Families of Congruences Modulo Powers of 2 for 2-Regular
Partitions with Designated Summands*, INTEGERS 24 (2024), Article A16, Corollary 4
(`integers-2024-A16-cor-4`). -/
public theorem oddDesignatedSummandsCount_sixteen_mul_add_twelve (n : ℕ) :
    oddDesignatedSummandsCount (16 * n + 12) ≡ 0 [ZMOD 4] := by
  have h := (oddDesignatedSummandsCount_four_mul_mod_four (4 * n + 3)).trans
    (oddDesignatedSummandsCount_odd_args_mod_four n).1
  simpa only [Nat.mul_add, ← Nat.mul_assoc, Nat.reduceMul] using h

end MetaMathlibExt
