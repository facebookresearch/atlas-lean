/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Matrix.OffsetDiagonalMean
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for offset-diagonal means, class block means and sign-phased vectors

The definitions are evaluated by unfolding them on small matrices and vectors with distinct
entries:

* `testMatrix` is a symmetric `4 × 4` matrix and `testValid = {0, 1, 3}` leaves out index `2`.
  The offset pairs at offset `1` are `{(0, 1)}` only, so the offset mean there is `4`, while the
  mean over all indices would be `16 / 3`; the offset means at `0`, `2` and `3` are `9`, `2` and
  `1`, and at offset `1` over `{0}` there is no pair, so the mean is `0`. Dividing by them gives
  `3 / 2` at `(0, 2)` and at `(2, 0)`, and `1` at `(1, 3)`.
* With the classes `0, 1, 1, 0`, the class block mean of `testMatrix` at classes `0, 1` is `4`
  over all indices and `3` over `testValid`; for the non-symmetric `2 × 2` matrix with rows
  `0, 1` and `5, 0` and classes `0, 1`, the block means at `(0, 1)` and `(1, 0)` are `1` and `5`.
* `![1, -1, 0, 0]` and `![1, 0, -1, 0]` have centered inner product `1` and sample correlation
  `1 / 2`; over `{0, 2}` the centered inner product of `![1, -1, 0, 0]` and `![2, 0, 1, 0]` is
  `1 / 2`. Phasing `![1, -1, 0, 0]` by `![-1, 0, 1, 0]` negates it, and by `![1, 0, -1, 0]` or
  by `![0, 0, 1, -1]` (centered inner product `0`) keeps it.
* For the non-symmetric matrix with rows `2, 1` and `3, 2`, dividing by offset means gives `3`
  at `(1, 0)`.
-/

@[expose] public section

namespace MetaMathlibExtTest.OffsetDiagonalMean

open MetaMathlibExt

/-- **Symmetric test matrix.** The `4 × 4` real matrix with rows `10, 4, 3, 1`, `4, 8, 5, 2`,
`3, 5, 6, 7` and `1, 2, 7, 9`.

Source: Open2C (N. Abdennur et al.), PLoS Comput. Biol. 20 (2024) e1012067, Results,
"Contacts-vs-distance & expected", paragraph 2 (averaging at each distance over valid pairs). -/
def testMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  !![10, 4, 3, 1; 4, 8, 5, 2; 3, 5, 6, 7; 1, 2, 7, 9]

/-- **Test set of admissible indices.** The indices `0`, `1` and `3` of `Fin 4`, leaving out `2`.

Source: Open2C (N. Abdennur et al.), PLoS Comput. Biol. 20 (2024) e1012067, Results,
"Contacts-vs-distance & expected", paragraph 2 (filtered-out bins). -/
def testValid : Finset (Fin 4) := {0, 1, 3}

/-- **Test class map.** The classes `0, 1, 1, 0` of the four indices.

Source: Open2C (N. Abdennur et al.), PLoS Comput. Biol. 20 (2024) e1012067, Results,
"Pairwise class-averaging & saddles", paragraph 2 (bins grouped into classes). -/
def testClasses : Fin 4 → Fin 2 := ![0, 1, 1, 0]

example : (0, 1) ∈ offsetPairs testValid 1 := by decide
example : (1, 2) ∉ offsetPairs testValid 1 := by decide
example : (1, 0) ∉ offsetPairs testValid 1 := by decide
example : offsetPairs testValid 1 = {(0, 1)} := by decide
example : offsetPairs testValid 0 = {(0, 0), (1, 1), (3, 3)} := by decide
example : offsetPairs testValid 2 = {(1, 3)} := by decide
example : offsetPairs testValid 3 = {(0, 3)} := by decide
example : offsetPairs ({0} : Finset (Fin 4)) 1 = ∅ := by decide

/-- The offset mean at offset `1` over `{0, 1, 3}` is `testMatrix 0 1 = 4`. -/
private theorem offsetMean_testMatrix_one : offsetMean testMatrix testValid 1 = 4 := by
  rw [offsetMean, show offsetPairs testValid 1 = {(0, 1)} by decide]
  simp [testMatrix]

/-- The offset mean at offset `0` over `{0, 1, 3}` is `(10 + 8 + 9) / 3 = 9`. -/
private theorem offsetMean_testMatrix_zero : offsetMean testMatrix testValid 0 = 9 := by
  rw [offsetMean, show offsetPairs testValid 0 = {(0, 0), (1, 1), (3, 3)} by decide]
  simp [testMatrix]
  norm_num

/-- The offset mean at offset `2` over `{0, 1, 3}` is `testMatrix 1 3 = 2`. -/
private theorem offsetMean_testMatrix_two : offsetMean testMatrix testValid 2 = 2 := by
  rw [offsetMean, show offsetPairs testValid 2 = {(1, 3)} by decide]
  simp [testMatrix]

/-- The offset mean at offset `3` over `{0, 1, 3}` is `testMatrix 0 3 = 1`. -/
private theorem offsetMean_testMatrix_three : offsetMean testMatrix testValid 3 = 1 := by
  rw [offsetMean, show offsetPairs testValid 3 = {(0, 3)} by decide]
  simp [testMatrix]

/-- Over all indices the offset mean at offset `1` is `(4 + 5 + 7) / 3 = 16 / 3`. -/
example : offsetMean testMatrix Finset.univ 1 = 16 / 3 := by
  rw [offsetMean, show offsetPairs (Finset.univ : Finset (Fin 4)) 1 = {(0, 1), (1, 2), (2, 3)} by
    decide]
  simp [testMatrix]
  norm_num

/-- Leaving out index `2` changes the offset mean at offset `1`. -/
example : offsetMean testMatrix testValid 1 ≠ offsetMean testMatrix Finset.univ 1 := by
  rw [offsetMean_testMatrix_one, offsetMean,
    show offsetPairs (Finset.univ : Finset (Fin 4)) 1 = {(0, 1), (1, 2), (2, 3)} by decide]
  simp [testMatrix]
  norm_num

/-- With no admissible pair the offset mean is Lean's `0`. -/
example : offsetMean testMatrix {0} 1 = 0 := by
  rw [offsetMean, show offsetPairs ({0} : Finset (Fin 4)) 1 = ∅ by decide]
  simp

/-- `testMatrix 0 2 / offsetMean testMatrix testValid 2 = 3 / 2`. -/
example : divOffsetMean testMatrix testValid 0 2 = 3 / 2 := by
  have h : ((2 : Fin 4) : ℤ) - ((0 : Fin 4) : ℤ) = 2 := by decide
  simp only [divOffsetMean, Matrix.of_apply, h]
  rw [show (2 : ℤ).natAbs = 2 from rfl, offsetMean_testMatrix_two]
  simp [testMatrix]

/-- The offset is `|i - j|`, so the entry at `(2, 0)` is also `3 / 2`. -/
example : divOffsetMean testMatrix testValid 2 0 = 3 / 2 := by
  have h : ((0 : Fin 4) : ℤ) - ((2 : Fin 4) : ℤ) = -2 := by decide
  simp only [divOffsetMean, Matrix.of_apply, h]
  rw [show (-2 : ℤ).natAbs = 2 from rfl, offsetMean_testMatrix_two]
  simp [testMatrix]

/-- `testMatrix 1 3 / offsetMean testMatrix testValid 2 = 1`. -/
example : divOffsetMean testMatrix testValid 1 3 = 1 := by
  have h : ((3 : Fin 4) : ℤ) - ((1 : Fin 4) : ℤ) = 2 := by decide
  simp only [divOffsetMean, Matrix.of_apply, h]
  rw [show (2 : ℤ).natAbs = 2 from rfl, offsetMean_testMatrix_two]
  simp [testMatrix]

/-- The entry at `(0, 3)` is divided by the offset mean at `3`, which is `1`. -/
example : divOffsetMean testMatrix testValid 0 3 = 1 := by
  have h : ((3 : Fin 4) : ℤ) - ((0 : Fin 4) : ℤ) = 3 := by decide
  simp only [divOffsetMean, Matrix.of_apply, h]
  rw [show (3 : ℤ).natAbs = 3 from rfl, offsetMean_testMatrix_three]
  simp [testMatrix]

/-- The class block pairs of classes `0, 1` over all indices. -/
example : classBlockPairs Finset.univ testClasses 0 1 = {(0, 1), (0, 2), (3, 1), (3, 2)} := by
  decide

/-- Over all indices the class block mean at classes `0, 1` is `(4 + 3 + 2 + 7) / 4 = 4`. -/
example : classBlockMean testMatrix Finset.univ testClasses 0 1 = 4 := by
  rw [classBlockMean,
    show classBlockPairs Finset.univ testClasses 0 1 = {(0, 1), (0, 2), (3, 1), (3, 2)} by decide]
  simp [testMatrix]
  norm_num

/-- Over `{0, 1, 3}` the class block mean at classes `0, 1` is `(4 + 2) / 2 = 3`. -/
example : classBlockMean testMatrix testValid testClasses 0 1 = 3 := by
  rw [classBlockMean, show classBlockPairs testValid testClasses 0 1 = {(0, 1), (3, 1)} by decide]
  simp [testMatrix]
  norm_num

/-- Over all indices the class block mean at classes `0, 0` is `(10 + 1 + 1 + 9) / 4`. -/
example : classBlockMean testMatrix Finset.univ testClasses 0 0 = 21 / 4 := by
  rw [classBlockMean,
    show classBlockPairs Finset.univ testClasses 0 0 = {(0, 0), (0, 3), (3, 0), (3, 3)} by decide]
  simp [testMatrix]
  norm_num

/-- For the non-symmetric matrix with rows `0, 1` and `5, 0`, the block mean at `(0, 1)` is `1`. -/
example : classBlockMean !![(0 : ℝ), 1; 5, 0] Finset.univ ![(0 : Fin 2), 1] 0 1 = 1 := by
  rw [classBlockMean,
    show classBlockPairs Finset.univ ![(0 : Fin 2), 1] 0 1 = {((0 : Fin 2), (1 : Fin 2))} by
      decide]
  simp

/-- For the same matrix, the block mean at `(1, 0)` is `5`: the first class indexes rows. -/
example : classBlockMean !![(0 : ℝ), 1; 5, 0] Finset.univ ![(0 : Fin 2), 1] 1 0 = 5 := by
  rw [classBlockMean,
    show classBlockPairs Finset.univ ![(0 : Fin 2), 1] 1 0 = {((1 : Fin 2), (0 : Fin 2))} by
      decide]
  simp

/-- The centered inner product of `![1, -1, 0, 0]` and `![1, 0, -1, 0]` is `1`. -/
private theorem centeredInner_test :
    centeredInner Finset.univ ![(1 : ℝ), -1, 0, 0] ![1, 0, -1, 0] = 1 := by
  simp [centeredInner, Finset.expect_eq_sum_div_card, Fin.sum_univ_four]

/-- Over `{0, 2}` the means are `1 / 2` and `3 / 2`, and the centered inner product of
`![1, -1, 0, 0]` and `![2, 0, 1, 0]` is `1 / 2`. -/
example : centeredInner ({0, 2} : Finset (Fin 4)) ![(1 : ℝ), -1, 0, 0] ![2, 0, 1, 0] = 1 / 2 := by
  simp [centeredInner, Finset.expect_eq_sum_div_card]
  norm_num

/-- The sample correlation of `![1, -1, 0, 0]` and `![1, 0, -1, 0]` is `1 / (√2 * √2) = 1 / 2`. -/
example : setCorrelation Finset.univ ![(1 : ℝ), -1, 0, 0] ![1, 0, -1, 0] = 1 / 2 := by
  have h2 : centeredInner Finset.univ ![(1 : ℝ), -1, 0, 0] ![1, -1, 0, 0] = 2 := by
    simp [centeredInner, Finset.expect_eq_sum_div_card, Fin.sum_univ_four]
    norm_num
  have h3 : centeredInner Finset.univ ![(1 : ℝ), 0, -1, 0] ![1, 0, -1, 0] = 2 := by
    simp [centeredInner, Finset.expect_eq_sum_div_card, Fin.sum_univ_four]
    norm_num
  rw [setCorrelation, centeredInner_test, h2, h3, Real.mul_self_sqrt (by norm_num)]

/-- Phasing `![1, -1, 0, 0]` by `![-1, 0, 1, 0]` (centered inner product `-1`) negates it. -/
example : phaseBy Finset.univ ![(-1 : ℝ), 0, 1, 0] ![1, -1, 0, 0] = ![-1, 1, 0, 0] := by
  have h : centeredInner Finset.univ ![(1 : ℝ), -1, 0, 0] ![-1, 0, 1, 0] = -1 := by
    simp [centeredInner, Finset.expect_eq_sum_div_card, Fin.sum_univ_four]
  simp only [phaseBy, h]
  norm_num

/-- Phasing `![1, -1, 0, 0]` by `![1, 0, -1, 0]` (centered inner product `1`) keeps it. -/
example : phaseBy Finset.univ ![(1 : ℝ), 0, -1, 0] ![1, -1, 0, 0] = ![1, -1, 0, 0] := by
  simp only [phaseBy, centeredInner_test]
  norm_num

/-- Phasing `![1, -1, 0, 0]` by `![0, 0, 1, -1]` (centered inner product `0`) keeps it: only a
negative centered inner product flips the sign. -/
example : phaseBy Finset.univ ![(0 : ℝ), 0, 1, -1] ![1, -1, 0, 0] = ![1, -1, 0, 0] := by
  have h : centeredInner Finset.univ ![(1 : ℝ), -1, 0, 0] ![0, 0, 1, -1] = 0 := by
    simp [centeredInner, Finset.expect_eq_sum_div_card, Fin.sum_univ_four]
  simp only [phaseBy, h, le_refl, ite_true]

/-- For the non-symmetric matrix with rows `2, 1` and `3, 2`, the entry `3` at `(1, 0)` is divided
by the offset mean `1` at offset `1`, read on the pair `(0, 1)`. -/
example : divOffsetMean !![(2 : ℝ), 1; 3, 2] Finset.univ 1 0 = 3 := by
  have hp : offsetPairs (Finset.univ : Finset (Fin 2)) 1 = {(0, 1)} := by decide
  have h : ((0 : Fin 2) : ℤ) - ((1 : Fin 2) : ℤ) = -1 := by decide
  simp only [divOffsetMean, Matrix.of_apply, h]
  rw [show (-1 : ℤ).natAbs = 1 from rfl, offsetMean, hp]
  simp

end MetaMathlibExtTest.OffsetDiagonalMean
