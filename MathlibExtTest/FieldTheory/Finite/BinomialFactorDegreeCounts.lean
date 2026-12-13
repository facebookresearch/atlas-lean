/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.FieldTheory.Finite.BinomialFactorDegreeCounts
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum

namespace Polynomial.BinomialFactorDegreeTests

private abbrev K := ZMod 3
private noncomputable abbrev I (M e : ℕ) := Nat.card {f : K[X] // f.Monic ∧ Irreducible f ∧
  f.natDegree = e ∧ f ∣ X ^ M - 1}

private theorem divisors_four : (4 : ℕ).divisors = {1, 2, 4} := by decide

-- The norm-one subgroup of the quartic extension of the ternary field has order 40.
example : I 40 1 = 2 ∧ I 40 2 = 3 ∧ I 40 4 = 8 := by
  have h (d : ℕ) (hd : 0 < d) : ∑ k ∈ d.divisors, k * I 40 k = Nat.gcd 40 (3 ^ d - 1) := by
    simpa only [I, Nat.card_eq_fintype_card (α := K), ZMod.card] using
      sum_degrees_irreducible_factors_X_pow_sub_one K (M := 40) (by decide) hd
  have h1 := h 1 (by decide); have h2 := h 2 (by decide); have h4 := h 4 (by decide)
  norm_num [Nat.prime_two.divisors, divisors_four] at h1 h2 h4
  omega

-- In characteristic three X⁶−1 = (X²−1)³. Counting multiplicities would give six, not two.
example : I 6 1 = 2 ∧ I 6 2 = 0 := by
  have h (e : ℕ) (he : 0 < e) : (e : ℤ) * I 6 e = ∑ d ∈ e.divisors,
      ArithmeticFunction.moebius (e / d) * (Nat.gcd 6 (3 ^ d - 1) : ℤ) := by
    simpa only [I, Nat.card_eq_fintype_card (α := K), ZMod.card] using
      natCard_irreducible_factors_X_pow_sub_one_degree K (M := 6) (by decide) he
  have h1 := h 1 (by decide); have h2 := h 2 (by decide)
  norm_num [Nat.prime_two.divisors, ArithmeticFunction.moebius_apply_prime Nat.prime_two] at h1 h2
  omega

-- Enumerate the three possible roots directly as an independent check of the linear count.
example : (Finset.univ.filter (fun a : K => a ^ 6 = 1)).card = 2 := by decide

end Polynomial.BinomialFactorDegreeTests
