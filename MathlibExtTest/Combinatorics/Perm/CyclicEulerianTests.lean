/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Perm.CyclicDescentDeletion
import MathlibExt.Combinatorics.Perm.EulerianCyclicAverage
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fin.VecNotation

/-!
# Closing edges and polynomial endpoint values

Reverse order on three letters recovers residue two and the transposed tail in the
rotation/head equivalence. Identity has one closing edge. Rational descent polynomials
read one and ten at two and four, while a rotation sum remains unnormalized.
-/

noncomputable section

namespace CyclicEulerianTests

open Equiv.Perm
open scoped BigOperators

private theorem fixed_tail :
    headFixingHom 2 (Equiv.swap (0 : Fin 2) 1) = Equiv.swap (1 : Fin 3) 2 := by
  change headFixingPermutation 2 (Equiv.swap (0 : Fin 2) 1) =
    Equiv.swap (1 : Fin 3) 2
  apply Equiv.ext
  intro i
  fin_cases i
  · exact headFixingPermutation_zero _ _
  · simpa [Equiv.swap_apply_def] using
      headFixingPermutation_succ 2 (Equiv.swap (0 : Fin 2) 1) (0 : Fin 2)
  · simpa [Equiv.swap_apply_def] using
      headFixingPermutation_succ 2 (Equiv.swap (0 : Fin 2) 1) (1 : Fin 2)

example : (rotationHeadEquiv 2).symm (Equiv.swap (0 : Fin 3) 2) =
    ((2 : Fin 3), Equiv.swap (0 : Fin 2) 1) := by
  have h : rotationHeadEquiv 2 ((2 : Fin 3), Equiv.swap (0 : Fin 2) 1) =
      Equiv.swap (0 : Fin 3) 2 := by
    change finRotate 3 ^ (2 : Fin 3).val * headFixingHom 2
      (Equiv.swap (0 : Fin 2) 1) = _
    rw [fixed_tail]
    apply Equiv.ext
    intro i
    fin_cases i <;> decide
  rw [← h]
  exact (rotationHeadEquiv 2).symm_apply_apply _

example : ∀ r : Fin 3, closingDescent (1 : Equiv.Perm (Fin 3)) r ↔ r = 0 := by
  intro r
  fin_cases r <;> unfold closingDescent <;> decide

example : ¬closingDescent (1 : Equiv.Perm (Fin 1)) 0 := by
  unfold closingDescent
  decide

example : (descentBinomialPolynomial 3 1).eval 2 = 1 ∧
    (descentBinomialPolynomial 3 1).eval 4 = 10 := by
  constructor <;>
    norm_num [descentBinomialPolynomial_eq_prod, Finset.prod_range_succ, Nat.factorial]

example : descentBinomialPolynomial 0 0 = 1 := by
  simp [descentBinomialPolynomial]

example : (∑ r : Fin 2, (descentBinomialPolynomial 2
    (descentNumber (finRotate 2 ^ r.val))).eval 2) = 4 := by
  have h := descentBinomial_rotation_average_two 1 (0 : Fin 2)
    (1 : Equiv.Perm (Fin 1))
  have hd : descentNumber (1 : Equiv.Perm (Fin 1)) = 0 :=
    (descentNumber_eq_zero_iff _).2 rfl
  have hv : (descentBinomialPolynomial 1 0).eval 2 = 2 := by
    norm_num [descentBinomialPolynomial_eq_prod, Finset.prod_range_succ, Nat.factorial]
  simpa only [Fin.val_zero, pow_zero, map_one, one_mul, hd, hv,
    show (2 : ℚ) * 2 = 4 by norm_num] using h

example :
    (∀ r : Fin 3,
      (descentBinomialPolynomial 3
        (descentNumber (headFixingHom 2 (Equiv.swap (0 : Fin 2) 1) *
          finRotate 3 ^ r.val))).eval 2 = (![1, 0, 1] : Fin 3 → ℚ) r) ∧
    (∑ r : Fin 3,
      (descentBinomialPolynomial 3
        (descentNumber (headFixingHom 2 (Equiv.swap (0 : Fin 2) 1) *
          finRotate 3 ^ r.val))).eval 2) = 2 := by
  constructor
  · intro r
    have hd : descentNumber (headFixingHom 2 (Equiv.swap (0 : Fin 2) 1) *
        finRotate 3 ^ r.val) = (![1, 2, 1] : Fin 3 → ℕ) r := by
      rw [fixed_tail]
      fin_cases r <;> unfold descentNumber descentPositions <;> decide
    rw [hd]
    fin_cases r <;>
      norm_num [descentBinomialPolynomial_eq_prod, Finset.prod_range_succ, Nat.factorial]
  · have h := descentBinomial_rotation_average_two 2 (0 : Fin 3)
      (Equiv.swap (0 : Fin 2) 1)
    have hd : descentNumber (Equiv.swap (0 : Fin 2) 1) = 1 := by
      unfold descentNumber descentPositions
      decide
    have hv : (descentBinomialPolynomial 2 1).eval 2 = 1 := by
      norm_num [descentBinomialPolynomial_eq_prod, Finset.prod_range_succ, Nat.factorial]
    simpa only [Fin.val_zero, pow_zero, one_mul, hd, hv, mul_one] using h

end CyclicEulerianTests
