/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Rat.SemilocalRingsByClassModEight

/-!
# Tests for Koenigsmann's Proposition 10
-/

set_option autoImplicit false

@[expose] public section

open scoped Pointwise

namespace SemilocalRingsByClassModEightTest

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private instance : Fact (Nat.Prime 11) := ⟨by decide⟩

private instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- Proposition 10(a): $1/3 \in T_{3,3} + T_{2,5}$. -/
example : (1 / 3 : ℚ) ∈ Rat.reducedTraceSumSet 3 3 + Rat.reducedTraceSumSet 2 5 := by
  rw [Rat.reducedTraceSumSet_three_three_add_two_five]
  change padicNorm 2 (1 / 3 : ℚ) ≤ 1
  rw [padicNorm.div, padicNorm.one,
    show (3 : ℚ) = ((3 : ℤ) : ℚ) by norm_num, (padicNorm.int_eq_one_iff 3).2 (by decide)]
  norm_num

/-- Proposition 10(a): $1/2 \notin T_{3,3} + T_{2,5}$. -/
example : (1 / 2 : ℚ) ∉ Rat.reducedTraceSumSet 3 3 + Rat.reducedTraceSumSet 2 5 := by
  rw [Rat.reducedTraceSumSet_three_three_add_two_five]
  change ¬padicNorm 2 (1 / 2 : ℚ) ≤ 1
  rw [padicNorm.div, padicNorm.one, show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num,
    padicNorm.padicNorm_p_of_prime]
  norm_num

/-- Proposition 10(b) for the prime $3$: $R^{[3]}_3 = \mathbb{Z}_{(3)}$. -/
example : Rat.koenigsmannR3 3 = {t : ℚ | padicNorm 3 t ≤ 1} := by
  simpa using Rat.koenigsmannR3_natCast_prime 3 rfl

/-- Proposition 10(b) for the prime $11 \equiv 3 \pmod 8$. -/
example : Rat.koenigsmannR3 11 = {t : ℚ | padicNorm 11 t ≤ 1} := by
  simpa using Rat.koenigsmannR3_natCast_prime 11 rfl

/-- Proposition 10(b) for the prime $5$: $R^{[5]}_5 = \mathbb{Z}_{(5)}$. -/
example : Rat.koenigsmannR5 5 = {t : ℚ | padicNorm 5 t ≤ 1} := by
  simpa using Rat.koenigsmannR5_natCast_prime 5 rfl

/-- Proposition 10(b) for the prime $7$: $R^{[7]}_7 = \mathbb{Z}_{(7)}$. -/
example : Rat.koenigsmannR7 7 = {t : ℚ | padicNorm 7 t ≤ 1} := by
  simpa using Rat.koenigsmannR7_natCast_prime 7 rfl

/-- Proposition 10(b), the case "otherwise": for $p = 5 \not\equiv 3$, at most $2$ is added to
$\mathbb{P}^{[3]}(5)$. -/
example : Rat.koenigsmannR3 5 = Rat.integralAtPrimes (Rat.oddValuationPrimesMod 3 5) ∨
    Rat.koenigsmannR3 5 =
      Rat.integralAtPrimes (Rat.oddValuationPrimesMod 3 5 ∪ {⟨2, Nat.prime_two⟩}) :=
  Rat.koenigsmannR3_eq_or (by norm_num)

/-- Proposition 10(b) from the congruence modulo $8\mathbb{Z}_{(2)}$. -/
example (p : ℚ) (h : Rat.ModEightTwoAdic p 5) :
    Rat.koenigsmannR5 p = Rat.integralAtPrimes (Rat.oddValuationPrimesMod 5 p) :=
  Rat.koenigsmannR5_eq_of_modEightTwoAdic h

/-- Proposition 10(c) for $p = 17$, $q = 3$: $17$ is not a square modulo $3$, so
$R^{[1]}_{17,3} = \mathbb{Z}_{(17)}$. -/
example : Rat.koenigsmannR1 17 3 = {t : ℚ | padicNorm 17 t ≤ 1} := by
  have h : legendreSym 3 ((17 : ℕ) : ℤ) = -1 := by
    rw [legendreSym.mod]
    norm_num
    rw [legendreSym.at_two (by decide)]
    rfl
  simpa using Rat.koenigsmannR1_natCast_prime 17 3 rfl rfl h

/-- Proposition 10(c) from the congruences modulo $8\mathbb{Z}_{(2)}$. -/
example (p q : ℚ) (hp : Rat.ModEightTwoAdic p 1) (hq : Rat.ModEightTwoAdic q 3) :
    Rat.koenigsmannR1 p q = Rat.integralAtPrimes
      (Rat.quaternionRamifiedPrimes (-2 * p) q ∩ Rat.quaternionRamifiedPrimes (2 * p) q) :=
  Rat.koenigsmannR1_eq_of_modEightTwoAdic hp hq

#check @Rat.integralAtPrimes_singleton
#check @Rat.reducedTraceSumSet_three_three_add_two_five
#check @Rat.koenigsmannR3_eq_of_modEightTwoAdic
#check @Rat.koenigsmannR5_eq_of_modEightTwoAdic
#check @Rat.koenigsmannR7_eq_of_modEightTwoAdic
#check @Rat.koenigsmannR3_eq_or
#check @Rat.koenigsmannR5_eq_or
#check @Rat.koenigsmannR7_eq_or
#check @Rat.koenigsmannR3_natCast_prime
#check @Rat.koenigsmannR5_natCast_prime
#check @Rat.koenigsmannR7_natCast_prime
#check @Rat.koenigsmannR1_eq_of_modEightTwoAdic
#check @Rat.koenigsmannR1_natCast_prime

end SemilocalRingsByClassModEightTest
