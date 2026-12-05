/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.QuadraticZetaQuotientCoefficients
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.Prime

/-!
# Values and Euler product of `|μ| ⋆ χ_D`: API checks

The conjuncts at a generic fundamental discriminant, and the values of `ν_{-4}` at a ramified, an
inert and a split prime, which exercise the `k - 1` exponent at `χ_D(p) = 0`.
-/

@[expose] public section

open ArithmeticFunction MetaMathlibExt MetaMathlibExt.AbsMoebiusKronecker

/-- `ν_D(1) = 1`, from multiplicativity. -/
example {D : ℤ} (hD : IsFundamentalDiscriminant D) : nu D 1 = 1 :=
  (absMoebius_mul_kroneckerSym_values_hasProd hD).1.map_one

/-- `ν_D(n) ≥ 0`. -/
example {D : ℤ} (hD : IsFundamentalDiscriminant D) : 0 ≤ nu D 12 :=
  (absMoebius_mul_kroneckerSym_values_hasProd hD).2.2.1 12

/-- The Euler product at `s = 2`, as a convergent product. -/
example {D : ℤ} (hD : IsFundamentalDiscriminant D) :
    HasProd (fun p : Nat.Primes => (1 + ((p : ℕ) : ℂ) ^ (-(2 : ℂ))) /
        (1 - (kroneckerSym D p : ℂ) * ((p : ℕ) : ℂ) ^ (-(2 : ℂ))))
      (LSeries (fun n => (nu D n : ℂ)) 2) :=
  (absMoebius_mul_kroneckerSym_values_hasProd hD).2.2.2 2 (by norm_num)

private theorem isFundamental_neg_four : IsFundamentalDiscriminant (-4) := by
  right
  refine ⟨-1, by norm_num, by simp, ?_⟩
  right
  decide

private theorem kroneckerSym_neg_four_two : kroneckerSym (-4) 2 = 0 := by
  norm_num [kroneckerSym_two, kroneckerAtTwo]

private theorem kroneckerSym_neg_four_three : kroneckerSym (-4) 3 = -1 := by
  rw [kroneckerSym_prime (-4) 3 Nat.prime_three]
  norm_num [kroneckerAtPrime, show (3 : ℕ) ≠ 2 by decide, Nat.prime_three]

private theorem kroneckerSym_neg_four_five : kroneckerSym (-4) 5 = 1 := by
  rw [kroneckerSym_prime (-4) 5 (by norm_num)]
  norm_num [kroneckerAtPrime, show (5 : ℕ) ≠ 2 by decide]

/-- Ramified prime `2`: `ν_{-4}(2) = 1` and `ν_{-4}(4) = 0`. -/
example : nu (-4) 2 = 1 ∧ nu (-4) 4 = 0 := by
  have h := (absMoebius_mul_kroneckerSym_values_hasProd isFundamental_neg_four).2.1
  refine ⟨?_, ?_⟩
  · simpa [kroneckerSym_neg_four_two] using h 2 Nat.prime_two 1 le_rfl
  · simpa [kroneckerSym_neg_four_two] using h 2 Nat.prime_two 2 (by norm_num)

/-- Inert prime `3`: `ν_{-4}(3) = 0`. -/
example : nu (-4) 3 = 0 := by
  simpa [kroneckerSym_neg_four_three] using
    (absMoebius_mul_kroneckerSym_values_hasProd isFundamental_neg_four).2.1 3 Nat.prime_three 1
      le_rfl

/-- Split prime `5`: `ν_{-4}(5) = 2`. -/
example : nu (-4) 5 = 2 := by
  have h := (absMoebius_mul_kroneckerSym_values_hasProd isFundamental_neg_four).2.1 5
    (by norm_num) 1 le_rfl
  rw [kroneckerSym_neg_four_five] at h
  simpa using h

#check @absMoebius_mul_kroneckerSym_values_hasProd
