/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummands
public import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummandsF1MulF3TwoDissection
public import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummandsModFour
public import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummandsOddDesignatedSummandsCountSixteenMulAddTwelve
public import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummandsOddDesignatedSummandsCountSixteenMulAddFourteen
public import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummandsOddDesignatedSummandsCountSixteenMulModEight
public import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummandsOddDesignatedSummandsCountTwoPowMulFourMulAddThree
public import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummandsOddDesignatedSummandsCountFourPowMulSixMulAddFive
public import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummandsOddDesignatedSummandsCountFortyEightMulAddTwentySix
public import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummandsOddDesignatedSummandsCountEightMulAddSix
public import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummandsOddDesignatedSummandsCountFourDissectionModFour
public import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummandsOddDesignatedSummandsCountTwoDissectionModFour
public import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummandsOddDesignatedSummandsCountEightDissectionModFour
public import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummandsOddDesignatedSummandsCountFourDissection

/-!
# Congruences modulo powers of 2 for 2-regular partitions with designated summands

Statements from James A. Sellers, *New Infinite Families of Congruences Modulo Powers of 2 for
2-Regular Partitions with Designated Summands*, INTEGERS 24 (2024), Article A16.

`PD_2(n)` (Andrews, Lewis, and Lovejoy's `PDO(n)`) counts the partitions of `n` with designated
summands in which every part is odd: in a partition into odd parts, exactly one occurrence of
each distinct part is designated, so `PD_2(4) = 5`. Its generating function is
`∑ PD_2(n) q^n = f_4 f_6^2 / (f_1 f_3 f_12)` (the paper's eq. (1), quoted from Andrews, Lewis,
and Lovejoy), where `f_k = (q^k; q^k)_∞` is `qEulerProduct k`, written `𝔣 k` below. We define
`PD_2(n)` as the `n`th coefficient of that quotient in `ℤ⟦X⟧` (the denominator has constant
coefficient `1`, so it is a unit). Eta-quotient identities are stated with denominators cleared;
a congruence `∑ a(n) q^n ≡ N / D (mod m)` between power series is stated coefficientwise as
`D · ∑ a(n) q^n ≡ N (mod m)`, which is equivalent because `D` is a unit of `ℤ⟦X⟧`.

The statements were checked against the arXiv version (arXiv:2306.15130v1, whose journal
reference is this article); the arXiv text numbers results by section (Theorem 1.2, Lemma 2.1,
...), and the labels below are the journal labels of the Drive corpus records.

The paper's Lemmas 1, 2 and 4 are already stated in this library:
`one_div_f1_pow_four_eight_twelve_two_dissection` (first conjunct),
`f1_sq_two_dissection`, and `qEulerProduct_pow_prime_pow_congruence`; the first identity of its
Lemma 3 is `one_div_f1_f3_two_dissection`, and its second identity is
`f1_mul_f3_two_dissection`, proved in
`MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummandsF1MulF3TwoDissection`.
`oddDesignatedSummandsCount_sixteen_mul_add_twelve` is proved in
`MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummandsOddDesignatedSummandsCountSixteenMulAddTwelve`.
`oddDesignatedSummandsCount_sixteen_mul_add_fourteen` is proved in
`MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummandsOddDesignatedSummandsCountSixteenMulAddFourteen`.
`oddDesignatedSummandsCount_sixteen_mul_mod_eight` is proved in
`MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummandsOddDesignatedSummandsCountSixteenMulModEight`.
`oddDesignatedSummandsCount_two_pow_mul_four_mul_add_three` is proved in
`MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummandsOddDesignatedSummandsCountTwoPowMulFourMulAddThree`.
`oddDesignatedSummandsCount_four_pow_mul_six_mul_add_five` is proved in
`MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummandsOddDesignatedSummandsCountFourPowMulSixMulAddFive`.
`oddDesignatedSummandsCount_fortyEight_mul_add_twentySix` is proved in
`MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummandsOddDesignatedSummandsCountFortyEightMulAddTwentySix`.
`oddDesignatedSummandsCount_eight_mul_add_six` is proved in
`MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummandsOddDesignatedSummandsCountEightMulAddSix`.
`oddDesignatedSummandsCount_four_dissection_mod_four` is proved in
`MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummandsOddDesignatedSummandsCountFourDissectionModFour`.
`oddDesignatedSummandsCount_two_dissection_mod_four` is proved in
`MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummandsOddDesignatedSummandsCountTwoDissectionModFour`.
`oddDesignatedSummandsCount_eight_dissection_mod_four` is proved in
`MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummandsOddDesignatedSummandsCountEightDissectionModFour`.
`oddDesignatedSummandsCount_four_dissection` is proved in
`MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummandsOddDesignatedSummandsCountFourDissection`.
-/

open PowerSeries
open scoped PowerSeries.WithPiTopology

namespace MetaMathlibExt

@[expose] public section

local notation "𝔣" => qEulerProduct

/-- **$\mathrm{PD}_2(2^\alpha (8n + 7))$ is divisible by 8.** Write $\mathrm{PD}_2(m)$ for the
number of partitions of $m$ with designated summands in which every part is odd. For all natural
numbers $\alpha$ and $n$, $\mathrm{PD}_2(2^\alpha (8n + 7)) \equiv 0 \pmod 8$.

Source: James A. Sellers, *New Infinite Families of Congruences Modulo Powers of 2 for 2-Regular
Partitions with Designated Summands*, INTEGERS 24 (2024), Article A16, Theorem 2
(`integers-2024-A16-thm-2`). -/
public theorem_wanted oddDesignatedSummandsCount_two_pow_mul_eight_mul_add_seven (α n : ℕ) :
    oddDesignatedSummandsCount (2 ^ α * (8 * n + 7)) ≡ 0 [ZMOD 8]

/-- **$PD_2(8n+7)$ is divisible by 8.** Let $PD_2(n)$ be the number of partitions of $n$ with
designated summands in which every part is odd. For every $n \ge 0$,
$PD_2(8n + 7) \equiv 0 \pmod 8$.

Source: James A. Sellers, *New Infinite Families of Congruences Modulo Powers of 2 for 2-Regular
Partitions with Designated Summands*, INTEGERS 24 (2024), Article A16, Theorem 9
(`integers-2024-A16-thm-9`). -/
public theorem_wanted oddDesignatedSummandsCount_eight_mul_add_seven (n : ℕ) :
    oddDesignatedSummandsCount (8 * n + 7) ≡ 0 [ZMOD 8]

/-- **$\mathrm{PD}_2(32n + 28)$ is divisible by 8.** Write $\mathrm{PD}_2(m)$ for the number of
partitions of $m$ with designated summands in which every part is odd. For every natural number $n$,
$\mathrm{PD}_2(32n + 28) \equiv 0 \pmod 8$.

Source: James A. Sellers, *New Infinite Families of Congruences Modulo Powers of 2 for 2-Regular
Partitions with Designated Summands*, INTEGERS 24 (2024), Article A16, Theorem 11
(`integers-2024-A16-thm-11`). -/
public theorem_wanted oddDesignatedSummandsCount_thirtyTwo_mul_add_twentyEight (n : ℕ) :
    oddDesignatedSummandsCount (32 * n + 28) ≡ 0 [ZMOD 8]

/-- **$\mathrm{PD}_2(64n + 56)$ is divisible by 8.** Write $\mathrm{PD}_2(m)$ for the number of
partitions of $m$ with designated summands in which every part is odd. For every natural number $n$,
$\mathrm{PD}_2(64n + 56) \equiv 0 \pmod 8$.

Source: James A. Sellers, *New Infinite Families of Congruences Modulo Powers of 2 for 2-Regular
Partitions with Designated Summands*, INTEGERS 24 (2024), Article A16, Theorem 12
(`integers-2024-A16-thm-12`). -/
public theorem_wanted oddDesignatedSummandsCount_sixtyFour_mul_add_fiftySix (n : ℕ) :
    oddDesignatedSummandsCount (64 * n + 56) ≡ 0 [ZMOD 8]

end

end MetaMathlibExt
