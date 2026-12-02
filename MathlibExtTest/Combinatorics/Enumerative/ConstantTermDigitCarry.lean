/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.ConstantTermDigitCarry

/-! # Tests for carries in shifted sums of constant terms -/

open MetaMathlibExt LaurentPolynomial

-- Compute coefficients over ℤ by multiplication by the three monomials, not by digits.
private def trinomialCoeff (α β γ : ℤ) : ℕ → ℤ → ℤ
  | 0, j => if j = 0 then 1 else 0
  | n + 1, j => trinomialCoeff α β γ n (j + 1) * α +
      trinomialCoeff α β γ n j * β + trinomialCoeff α β γ n (j - 1) * γ

private theorem coeff_eq_trinomialCoeff (α β γ : ℤ) (n : ℕ) (j : ℤ) :
    (linearLaurent α β γ ^ n).coeff j = trinomialCoeff α β γ n j := by
  induction n generalizing j with
  | zero =>
    simp [trinomialCoeff, AddMonoidAlgebra.one_def, Finsupp.single_apply, eq_comm,
      -single_eq_C_mul_T]
  | succ n ih =>
    rw [pow_succ]
    nth_rw 2 [linearLaurent]
    rw [← single_eq_C_mul_T α (-1), ← single_eq_C β, ← single_eq_C_mul_T γ 1]
    simp only [mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      AddMonoidAlgebra.coeff_mul_single_apply, ih, neg_neg, neg_zero, add_zero,
      trinomialCoeff, sub_eq_add_neg]

-- 3 = 11₂. The i = 1 term carries; dropping it changes the residue from 1 to 0.
example :
    let a := fun r : ℕ => (linearLaurent 1 1 1 ^ r).coeff 0
    (2 * a 3 - 3 * a 4 ≡ a 0 * a 1 * (2 * a 1 - 3 * a 0) [ZMOD 2]) ∧
      ¬(2 * a 3 - 3 * a 4 ≡ a 0 * a 1 * (2 * a 1) [ZMOD 2]) := by
  simp only [coeff_eq_trinomialCoeff]
  decide

-- 5 = 12₃. Shifts 1 and 2 both carry, leaving new last digits 0 and 1 respectively.
-- Neither retaining the old high digits nor dropping the carry gives the correct residue.
example :
    let a := fun r : ℕ => (linearLaurent 1 1 2 ^ r).coeff 0
    let total := 2 * a 5 - 2 * a 6 + 4 * a 7
    let low := a 0 * a 1 * (2 * a 2)
    let high := -2 * a 0 + 4 * a 1
    (total ≡ low + a 0 * a 2 * high [ZMOD 3]) ∧
      ¬(total ≡ low [ZMOD 3]) ∧ ¬(total ≡ low + a 0 * a 1 * high [ZMOD 3]) := by
  simp only [coeff_eq_trinomialCoeff]
  decide

-- The upper sum is empty at the zero exponent and zero last digit.
example :
    let a := fun r : ℕ => (linearLaurent 0 (-2) 1 ^ r).coeff 0
    (2 * a 0 - 3 * a 1 ≡ a 0 * a 0 * a 2 ^ 0 * (2 * a 0 - 3 * a 1) [ZMOD 3]) ∧
      a 0 = 1 ∧ 2 * a 0 - 3 * a 1 = 8 := by
  simp only [coeff_eq_trinomialCoeff]
  decide

-- The theorem is available from an ordinary client, without WantedExt or private imports.
example :
    let a := fun r : ℕ => (linearLaurent 1 1 2 ^ r).coeff 0
    (∑ i ∈ Finset.range 3, (if i = 1 then -2 else (i : ℤ) + 2) * a (5 + i)) ≡
      a 0 * (a 1 * a 2 ^ 0 * (∑ i ∈ Finset.range 1,
        (if i = 1 then -2 else (i : ℤ) + 2) * a (2 + i)) + a 2 *
        ∑ i ∈ Finset.Icc (1 : ℕ) 2, (if i = 1 then -2 else (i : ℤ) + 2) * a (i - 1)) [ZMOD 3] :=
  constantTermLinearCombination_digit_decomposition 1 1 2 (by decide)
    (fun i => if i = 1 then -2 else (i : ℤ) + 2)
    2 3 0 1 0 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) rfl
