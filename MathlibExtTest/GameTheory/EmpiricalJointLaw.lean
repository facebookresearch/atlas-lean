/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.EmpiricalJointLaw

/-! # Tests for empirical joint laws, marginals and products -/

open Finset
open scoped BigOperators
open MathlibExt.GameTheory.NoRegretDynamics MathlibExt.GameTheory.CorrelatedEquilibrium
open MathlibExt.GameTheory.EmpiricalJointLaw

namespace MathlibExtTest.GameTheory.EmpiricalJointLaw

/-! ### Joint frequency versus product of the marginals -/

/-- The alternating diagonal record puts joint mass `0` on `(0, 1)`, while the product of its
marginals puts `1 / 4` there. -/
example : empirical diagonalPlay ![0, 1] = 0 ∧
    productDist (marginal (empirical diagonalPlay)) ![0, 1] = 1 / 4 :=
  ⟨diagonal_empirical_offDiag.1, diagonal_product_offDiag.1⟩

/-- Total off-diagonal mass: `0` jointly, `1 / 2` under the product. -/
example : empirical diagonalPlay ![0, 1] + empirical diagonalPlay ![1, 0] = 0 ∧
    productDist (marginal (empirical diagonalPlay)) ![0, 1] +
      productDist (marginal (empirical diagonalPlay)) ![1, 0] = 1 / 2 := by
  rw [diagonal_empirical_offDiag.1, diagonal_empirical_offDiag.2, diagonal_product_offDiag.1,
    diagonal_product_offDiag.2]
  norm_num

/-- The two laws have the same marginals, so marginals cannot detect the correlation. -/
example (i a : Fin 2) :
    marginal (productDist (marginal (empirical diagonalPlay))) i a =
      marginal (empirical diagonalPlay) i a :=
  marginal_productDist _ i (fun l _ => (isDistribution_marginal
    (isDistribution_empirical diagonalPlay) l).2) a

/-- Three players with two actions play `(0, 0, 0)`, `(1, 1, 0)` and `(1, 0, 1)`. -/
def play3 : Fin 3 → (Fin 3 → Fin 2) :=
  ![![0, 0, 0], ![1, 1, 0], ![1, 0, 1]]

/-- With three players the profile `(1, 1, 1)` is never played, but the product of the marginals
`2/3`, `1/3`, `1/3` gives it mass `2 / 27`. -/
example : empirical play3 ![1, 1, 1] = 0 ∧
    productDist (marginal (empirical play3)) ![1, 1, 1] = 2 / 27 := by
  have hc : (#{t | play3 t = ![1, 1, 1]}) = 0 := by decide
  have h0 : (#{t | play3 t 0 = 1}) = 2 := by decide
  have h1 : (#{t | play3 t 1 = 1}) = 1 := by decide
  have h2 : (#{t | play3 t 2 = 1}) = 1 := by decide
  refine ⟨by simp [empirical, hc], ?_⟩
  simp only [productDist, Fin.prod_univ_three]
  change marginal (empirical play3) 0 1 * marginal (empirical play3) 1 1 *
    marginal (empirical play3) 2 1 = 2 / 27
  rw [marginal_empirical, marginal_empirical, marginal_empirical, h0, h1, h2]
  norm_num

/-! ### Average of mixed plays -/

/-- Both players mix `(3/4, 1/4)` in round `0` and `(1/4, 3/4)` in round `1`. -/
noncomputable def σmix (t : Fin 2) (_ : Fin 2) (a : Fin 2) : ℝ :=
  if a = t then 3 / 4 else 1 / 4

/-- The averaged mixed strategies are uniform. -/
example (i a : Fin 2) : marginal (𝔼 t, productDist (σmix t)) i a = 1 / 2 := by
  rw [marginal_expect_productDist _ i fun t l _ => by
    fin_cases t <;> simp [σmix, Fin.sum_univ_two] <;> norm_num]
  rw [Finset.expect_eq_sum_div_card]
  fin_cases a <;> simp [σmix, Fin.sum_univ_two] <;> norm_num

/-- The average of the two product laws gives `(0, 1)` mass `3 / 16`, but the product of the
averaged (uniform) strategies gives it `1 / 4`: an average of product laws need not be a
product. -/
example : (𝔼 t, productDist (σmix t)) ![0, 1] = 3 / 16 ∧
    productDist (fun (_ : Fin 2) (_ : Fin 2) => (1 / 2 : ℝ)) ![0, 1] = 1 / 4 := by
  constructor
  · rw [Finset.expect_apply, Finset.expect_eq_sum_div_card]
    simp [productDist, σmix, Fin.sum_univ_two, Fin.prod_univ_two]
    norm_num
  · norm_num [productDist, Fin.prod_univ_two]

/-- One round of uniform mixed play that happens to realize `(0, 0)`: the joint frequency gives
`(0, 0)` mass `1`, the law it was drawn from gives it `1 / 4`. -/
example : empirical (fun _ : Fin 1 => (![0, 0] : Fin 2 → Fin 2)) ![0, 0] = 1 ∧
    (𝔼 _t : Fin 1, productDist fun (_ : Fin 2) (_ : Fin 2) => (1 / 2 : ℝ)) ![0, 0] = 1 / 4 := by
  constructor
  · simp [empirical]
  · rw [Finset.expect_apply, Finset.expect_const univ_nonempty]
    norm_num [productDist, Fin.prod_univ_two]

/-- Expectations under the average of two laws are the average of the two expectations. -/
example (μ : Fin 2 → (Fin 2 → Fin 2) → ℝ) (g : (Fin 2 → Fin 2) → ℝ) :
    ∑ s, (𝔼 t, μ t) s * g s = ((∑ s, μ 0 s * g s) + ∑ s, μ 1 s * g s) / 2 := by
  rw [sum_expect_mul, Finset.expect_eq_sum_div_card, Fin.sum_univ_two]
  norm_num

/-- The marginal of the average of two laws is the average of their marginals. -/
example (μ : Fin 2 → (Fin 2 → Fin 2) → ℝ) (i a : Fin 2) :
    marginal (𝔼 t, μ t) i a = (marginal (μ 0) i a + marginal (μ 1) i a) / 2 := by
  rw [marginal_expect, Finset.expect_eq_sum_div_card, Fin.sum_univ_two]
  norm_num

/-! ### Last action and point masses -/

/-- The last action is not the empirical law: the point mass at `(1, 1)` gives `(0, 0)` mass
`0`, the joint record gives it `1 / 2`. -/
example : (Pi.single (diagonalPlay 1) (1 : ℝ) : (Fin 2 → Fin 2) → ℝ) ![0, 0] ≠
    empirical diagonalPlay ![0, 0] := by
  have h : (#{t | diagonalPlay t = ![0, 0]}) = 1 := by decide
  have hne : (![0, 0] : Fin 2 → Fin 2) ≠ diagonalPlay 1 := by decide
  simp [empirical, h, hne]

/-- The joint frequency is the average of point masses, hence a distribution. -/
example : IsDistribution (𝔼 t, Pi.single (diagonalPlay t) (1 : ℝ)) := by
  rw [← empirical_eq_expect_single]
  exact isDistribution_empirical _

/-- Constant play has a product joint law. -/
example : empirical (fun _ : Fin 3 => (![1, 0] : Fin 2 → Fin 2)) =
    productDist (fun i => Pi.single ((![1, 0] : Fin 2 → Fin 2) i) (1 : ℝ)) := by
  rw [productDist_single, empirical_eq_expect_single, Finset.expect_const univ_nonempty]

/-! ### The normalization hypothesis of `marginal_productDist` -/

/-- Negative control: with all weights `1` the marginal of the product is `2`, not the factor
`1`, so the other players' normalization cannot be dropped. -/
example : marginal (productDist fun (_ : Fin 2) (_ : Fin 2) => (1 : ℝ)) 0 0 = 2 := by
  have h : (univ.filter fun s : Fin 2 → Fin 2 => s 0 = 0) = {![0, 0], ![0, 1]} := by decide
  rw [marginal, h, sum_pair (by decide)]
  norm_num [productDist]

/-- Player `0`'s own factor need not be normalized: weights `(5, 7)` against a normalized
opponent give the marginal `7`. -/
example : marginal (productDist fun (i : Fin 2) (a : Fin 2) =>
      if i = 0 then ![5, 7] a else (1 / 2 : ℝ)) 0 1 = 7 := by
  rw [marginal_productDist _ 0 fun l hl => by
    fin_cases l
    · exact absurd rfl hl
    · simp]
  simp

end MathlibExtTest.GameTheory.EmpiricalJointLaw
