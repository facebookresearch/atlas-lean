/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SZumkeller
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Factorization.Basic
import MathlibExt.NumberTheory.SZumkellerEightLeCardPrimeFactorsOfIsSZumkellerOdd
import MathlibExt.NumberTheory.SZumkellerIsSquareOfIsSZumkellerOdd

/-!
# A lower bound for odd s-Zumkeller numbers divisible by three

An odd s-Zumkeller number divisible by three is the square of a natural number with at least
eight distinct odd prime factors. The product of the eight smallest odd primes bounds that
square root from below.

## References

* Jayanta Kalita and Helen K. Saikia, *A Study on Generalized Zumkeller Numbers*, INTEGERS 24
  (2024), Article A95, pp. 1–11, Proposition 8 (p. 7), using Propositions 6(ii) and 7.
  https://zenodo.org/records/13992596/files/y95.pdf
* `MathlibExt.NumberTheory.SZumkellerEightLeCardPrimeFactorsOfIsSZumkellerOdd`:
  `prod_le_prod_small_primes` uses the analogous comparison of products over set differences
  for a decreasing function of the primes.
-/

namespace MetaMathlibExt

/-- **Lower bound for odd s-Zumkeller numbers divisible by 3.** Every odd s-Zumkeller number $n$
divisible by $3$ satisfies
$n \ge 12442607161209225 = (3 \cdot 5 \cdot 7 \cdot 11 \cdot 13 \cdot 17 \cdot 19 \cdot 23)^2$.

Source: Jayanta Kalita and Helen K. Saikia, *A Study on Generalized Zumkeller
Numbers*, INTEGERS 24 (2024), Article A95, Proposition 8. -/
public theorem le_of_isSZumkeller_odd_three_dvd (n : ℕ) (h : IsSZumkeller n)
    (ho : Odd n) (h3 : 3 ∣ n) : 12442607161209225 ≤ n := by
  obtain ⟨m, hm⟩ := (isSquare_of_isSZumkeller_odd n h ho).exists_sq
  have hcard := eight_le_card_primeFactors_of_isSZumkeller_odd n h ho h3
  rw [hm, Nat.primeFactors_pow m (by decide : 2 ≠ 0)] at hcard
  have hmOdd : Odd m := (Nat.odd_pow_iff (by decide : 2 ≠ 0)).mp (hm ▸ ho)
  let small := (Finset.range 24).filter fun p => p.Prime ∧ p ≠ 2
  have hsmall : small.card = 8 := by decide
  have hcardDiff : (small \ m.primeFactors).card ≤ (m.primeFactors \ small).card :=
    Finset.card_sdiff_le_card_sdiff_iff.mpr (hsmall.trans_le hcard)
  -- Each omitted small prime is at most 24; each extra prime factor is at least 24.
  have hdiff : (∏ p ∈ small \ m.primeFactors, p) ≤ ∏ p ∈ m.primeFactors \ small, p := by
    calc
      (∏ p ∈ small \ m.primeFactors, p) ≤ 24 ^ (small \ m.primeFactors).card := by
        rw [← Finset.prod_const]
        exact Finset.prod_le_prod fun p hp =>
          (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).1).le
      _ ≤ 24 ^ (m.primeFactors \ small).card := Nat.pow_le_pow_right (by decide) hcardDiff
      _ ≤ ∏ p ∈ m.primeFactors \ small, p := by
        rw [← Finset.prod_const]
        refine Finset.prod_le_prod fun p hp => Nat.le_of_not_gt fun hp24 => ?_
        obtain ⟨hpm, hps⟩ := Finset.mem_sdiff.mp hp
        apply hps
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp24, Nat.prime_of_mem_primeFactors hpm,
          fun he => hmOdd.not_two_dvd_nat (he ▸ Nat.dvd_of_mem_primeFactors hpm)⟩
  have hleft : small ∩ m.primeFactors ⊆ small := Finset.inter_subset_left
  have hright : small ∩ m.primeFactors ⊆ m.primeFactors := Finset.inter_subset_right
  have hprod : (∏ p ∈ small, p) ≤ ∏ p ∈ m.primeFactors, p := by
    rw [← Finset.prod_sdiff hleft, ← Finset.prod_sdiff hright,
      Finset.sdiff_inter_self_left, Finset.sdiff_inter_self_right]
    exact Nat.mul_le_mul_right _ hdiff
  calc
    12442607161209225 = (∏ p ∈ small, p) ^ 2 := by decide
    _ ≤ m ^ 2 := Nat.pow_le_pow_left
      (hprod.trans (Nat.le_of_dvd hmOdd.pos (Nat.prod_primeFactors_dvd m))) 2
    _ = n := hm.symm

end MetaMathlibExt
