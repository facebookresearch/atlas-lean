/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ConsecutiveLargestPrimeFactorsErdosProblem649

open MathlibExt.NumberTheory.ConsecutiveLargestPrimeFactorsErdosProblem649Wanted

-- Exponents in the three residue classes modulo 3 never give −1 modulo 7.
example : 2 ^ 3 % 7 = 1 := by decide
example : 2 ^ 4 % 7 = 2 := by decide
example : 2 ^ 5 % 7 = 4 := by decide

-- At these powers of 2, the successors 9, 17 and 33 have largest prime factors 3, 17 and 11.
example : (8 : ℕ).primeFactors.sup id = 2 ∧ (9 : ℕ).primeFactors.sup id = 3 := by decide +kernel
example : (16 : ℕ).primeFactors.sup id = 2 ∧ (17 : ℕ).primeFactors.sup id = 17 := by decide +kernel
example : (32 : ℕ).primeFactors.sup id = 2 ∧ (33 : ℕ).primeFactors.sup id = 11 := by decide +kernel

-- The obstruction is for the ordered pair (2, 7); the reverse pair occurs at n = 7.
example : (7 : ℕ).primeFactors.sup id = 7 ∧ (8 : ℕ).primeFactors.sup id = 2 := by decide +kernel

example : ¬ consecutiveLargestPrimeFactors := consecutiveLargestPrimeFactors_refuted
