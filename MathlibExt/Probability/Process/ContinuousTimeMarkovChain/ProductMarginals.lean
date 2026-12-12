/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.RateMatrix
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Data.Fintype.BigOperators

/-!
# Stationary marginals of a product generator

Summing out a coordinate annihilates its generator term by conservation of mass. The
joint stationary law itself need not be a product of its marginals.
-/

@[expose] public section

open Matrix Finset
open scoped Kronecker

namespace ProbabilityTheory

private theorem productGenerator_apply {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (A : Matrix I I ℝ) (B : Matrix J J ℝ)
    (p : I × J → ℝ) (i : I) (j : J) :
    (p ᵥ* (A ⊗ₖ (1 : Matrix J J ℝ) + (1 : Matrix I I ℝ) ⊗ₖ B)) (i, j) =
      (∑ a, p (a, j) * A a i) + ∑ b, p (i, b) * B b j := by
  simp [vecMul, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    mul_add, sum_add_distrib, mul_ite, ite_mul]

/-- For finite component state spaces and real rate matrices `A`, `B`, any nonnegative row
`p` of total mass one stationary for `A ⊗ 1 + 1 ⊗ B` has stationary probability marginals
for `A` and `B`. Each diagonal entry of the product generator is the negative of the sum of the
two component exit rates. Transitions never change both coordinates at once. No irreducibility
or factorization of `p` is assumed.
Sources: Kirkilionis and Sbano, arXiv:0803.0635v3, §3.1, Eqs. (15)–(16), Prop. 3.1. -/
theorem stationary_marginals_kroneckerSum {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {A : Matrix I I ℝ} {B : Matrix J J ℝ}
    (hA : IsRateMatrix A) (hB : IsRateMatrix B) {p : I × J → ℝ}
    (hp : ∀ k, 0 ≤ p k) (hm : ∑ k, p k = 1)
    (hs : p ᵥ* (A ⊗ₖ (1 : Matrix J J ℝ) + (1 : Matrix I I ℝ) ⊗ₖ B) = 0) :
    let u := fun i => ∑ j, p (i, j)
    let v := fun j => ∑ i, p (i, j)
    ((∀ i, 0 ≤ u i) ∧ ∑ i, u i = 1 ∧ u ᵥ* A = 0) ∧
      ((∀ j, 0 ≤ v j) ∧ ∑ j, v j = 1 ∧ v ᵥ* B = 0) := by
  dsimp only
  have h (i : I) (j : J) : (∑ a, p (a, j) * A a i) + ∑ b, p (i, b) * B b j = 0 := by
    rw [← productGenerator_apply A B p i j, hs, Pi.zero_apply]
  have hm' := hm
  rw [Fintype.sum_prod_type] at hm
  rw [Fintype.sum_prod_type_right] at hm'
  refine ⟨⟨fun i => sum_nonneg fun j _ => hp (i,j), hm, funext fun i => ?_⟩,
    ⟨fun j => sum_nonneg fun i _ => hp (i,j), hm', funext fun j => ?_⟩⟩
  · have he := congrArg (fun z : J → ℝ => ∑ j, z j) (funext (h i))
    simp only [sum_add_distrib, sum_const_zero] at he
    rw [sum_comm (f := fun j b => p (i, b) * B b j)] at he
    simp only [← mul_sum, hB.sum_row, mul_zero, sum_const_zero, add_zero] at he
    rw [sum_comm] at he
    simpa only [vecMul, dotProduct, sum_mul, Pi.zero_apply] using he
  · have he := congrArg (fun z : I → ℝ => ∑ i, z i) (funext fun i => h i j)
    simp only [sum_add_distrib, sum_const_zero] at he
    rw [sum_comm (f := fun i a => p (a, j) * A a i)] at he
    simp only [← mul_sum, hA.sum_row, mul_zero, sum_const_zero, zero_add] at he
    rw [sum_comm] at he
    simpa only [vecMul, dotProduct, sum_mul, Pi.zero_apply] using he

end ProbabilityTheory
