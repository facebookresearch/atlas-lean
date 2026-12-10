/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.CatalanWordsCapacityCatalanMaxEndCapacityDistGenFun

/-!
# Tests for the capacity generating function of Catalan words ending in their largest letter

The instance at `i = 2`, where the product has two factors and the second factor has a
nonempty inner sum, with three coefficient corollaries. At $x^5$ the inner sum, the dilated and
inverted denominators and the exponents of $q$ all enter.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.CatalanWordsCapacityCatalanMaxEndCapacityDistGenFun

open MetaMathlibExt Polynomial LaurentPolynomial

-- The instance at `i = 2`: two factors, the second with a nonempty inner sum.
example : PowerSeries.mk (fun n => toLaurent (catalanMaxEndCapacityDist n 2)) =
    PowerSeries.X ^ 2 * ∏ j ∈ Finset.Icc 1 2,
      PowerSeries.invOfUnit (1 - PowerSeries.X -
        PowerSeries.X *
          PowerSeries.invOfUnit (dilateInvertSeries j (catalanGrowthDen (j - 1))) 1 *
          ∑ m ∈ Finset.Icc 1 (j - 1),
            PowerSeries.C (T (((j * (j - m) + m.choose 2 : ℕ) : ℤ) - (j.choose 2 : ℕ))) *
              PowerSeries.X ^ (j - m) * dilateInvertSeries j (catalanGrowthDen (m - 1))) 1 :=
  catalanMaxEndCapacityDist_genFun 2 (by decide)

-- No Catalan word of length zero ends in `2`.
example : PowerSeries.coeff 0 (PowerSeries.mk (fun n =>
    toLaurent (catalanMaxEndCapacityDist n 2))) = 0 := by
  rw [catalanMaxEndCapacityDist_genFun 2 (by decide)]
  simp [PowerSeries.coeff_X_pow_mul']

private theorem coeff_zero_mul (f g : PowerSeries (LaurentPolynomial ℤ)) :
    PowerSeries.coeff 0 (f * g) = PowerSeries.coeff 0 f * PowerSeries.coeff 0 g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]

-- The word `12` is the unique Catalan word of length two ending in `2`.
example : PowerSeries.coeff 2 (PowerSeries.mk (fun n =>
    toLaurent (catalanMaxEndCapacityDist n 2))) = 1 := by
  rw [catalanMaxEndCapacityDist_genFun 2 (by decide)]
  simp only [PowerSeries.coeff_X_pow_mul']
  rw [ite_eq_left (by decide : (2 : ℕ) ≤ 2), show (2 : ℕ) - 2 = 0 from by decide,
    show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide,
    Finset.prod_insert (by decide), Finset.prod_singleton, coeff_zero_mul]
  simp [PowerSeries.coeff_invOfUnit]

-- At `x^5` for `i = 2`, the words 11212, 12122 and 12212 have capacity one, 12112 has capacity
-- two, and 11112, 11122, 11222 and 12222 have none. In the formula the term `q^2` needs the
-- inner sum's factor `q^(j(j-m) + C(m,2) - C(j,2)) = q` and the dilated, inverted denominator
-- `d_1(q^2 x; 1/q) = 1 - q x`, whose coefficient `-q` first enters at this power of `x`.
example : PowerSeries.coeff 5 (PowerSeries.X ^ 2 * ∏ j ∈ Finset.Icc 1 2,
      PowerSeries.invOfUnit (1 - PowerSeries.X -
        PowerSeries.X *
          PowerSeries.invOfUnit (dilateInvertSeries j (catalanGrowthDen (j - 1))) 1 *
          ∑ m ∈ Finset.Icc 1 (j - 1),
            PowerSeries.C (T (((j * (j - m) + m.choose 2 : ℕ) : ℤ) - (j.choose 2 : ℕ))) *
              PowerSeries.X ^ (j - m) * dilateInvertSeries j (catalanGrowthDen (m - 1))) 1) =
    4 + 3 * T 1 + T 2 := by
  rw [← catalanMaxEndCapacityDist_genFun 2 (by decide), PowerSeries.coeff_mk]
  have hw : wordsBoundedBy (wordsEndingIn (catalanWords 5) 2) 2 =
      {![1, 1, 1, 1, 2], ![1, 1, 1, 2, 2], ![1, 1, 2, 1, 2], ![1, 1, 2, 2, 2],
        ![1, 2, 1, 1, 2], ![1, 2, 1, 2, 2], ![1, 2, 2, 1, 2], ![1, 2, 2, 2, 2]} := by
    decide +kernel
  have hcap : wordCapacity ![1, 1, 1, 1, 2] = 0 ∧ wordCapacity ![1, 1, 1, 2, 2] = 0 ∧
      wordCapacity ![1, 1, 2, 1, 2] = 1 ∧ wordCapacity ![1, 1, 2, 2, 2] = 0 ∧
      wordCapacity ![1, 2, 1, 1, 2] = 2 ∧ wordCapacity ![1, 2, 1, 2, 2] = 1 ∧
      wordCapacity ![1, 2, 2, 1, 2] = 1 ∧ wordCapacity ![1, 2, 2, 2, 2] = 0 := by
    decide
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := hcap
  rw [catalanMaxEndCapacityDist, hw, capacityDist]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈]
  simp only [pow_zero, pow_one, map_add, map_one, map_pow, toLaurent_X, T_pow]
  ring_nf

end MathlibExtTest.Combinatorics.Enumerative.CatalanWordsCapacityCatalanMaxEndCapacityDistGenFun
