/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import MathlibExt.NumberTheory.FunctionField.MonicConvolution

/-! # Tests for shifted monic Dirichlet convolution sums -/

open MetaMathlibExt Polynomial UniqueFactorizationMonoid

namespace MonicConvolutionShiftedSumTest

private abbrev P := (ZMod 2)[X]

-- The divisor formula with both characters identically one.
private noncomputable def divisorSum (f : P) (n : ℕ) : ℂ :=
  ∑ᶠ d ∈ {d : P | d.Monic ∧ d ∣ f},
    ∑ᶠ ℓ ∈ {ℓ : P | ℓ.Monic ∧ ℓ ∣ d},
      (moebius ℓ : ℂ) * monicConvPartialSum (fun _ : P => 1) (fun _ => 1)
        ((n : ℤ) - (f * ℓ).natDegree)

private theorem monic_divisors_one : {d : P | d.Monic ∧ d ∣ 1} = {1} := by
  ext d
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun h => h.1.isUnit_iff.mp (isUnit_of_dvd_one h.2), ?_⟩
  rintro rfl
  exact ⟨monic_one, dvd_rfl⟩

-- At cutoff zero the weighted identity has just one term, with weight μ(1) = 1.
example : monicConvShiftedSum (fun _ : P => 1) (fun _ : P => 1) 1 0 = 1 := by
  have hset : {f : P | f.Monic ∧ f.natDegree ≤ 0} = {1} := by
    ext f
    exact monic_natDegree_le_zero_iff
  have h := weightedMonicConvSum_eq_sum_shifted (fun _ : P => 1) (fun _ => 1) (fun _ => 1) 0
  rw [hset, finsum_mem_singleton, weightedMonicConvSum_zero, monicDirichletConv_one] at h
  simpa using h.symm

-- On the divisor side, d = ℓ = 1 and the unshifted cutoff is also zero.
example : divisorSum 1 0 = 1 := by
  rw [divisorSum, monic_divisors_one, finsum_mem_singleton, monic_divisors_one, finsum_mem_singleton]
  simp [monicConvPartialSum_zero]

-- The cutoff zero excludes every product divisible by X.
example : monicConvShiftedSum (fun _ : P => 1) (fun _ : P => 1) X 0 = 0 := by
  exact monicConvShiftedSum_of_lt _ _ (by simp)

-- Every inner cutoff is negative, even when ℓ is the unit divisor.
example : divisorSum X 0 = 0 := by
  unfold divisorSum
  apply finsum_mem_eq_zero_of_forall_eq_zero
  intro d _
  apply finsum_mem_eq_zero_of_forall_eq_zero
  intro ℓ hℓ
  have hneg : ((0 : ℕ) : ℤ) - (X * ℓ).natDegree < 0 := by
    rw [natDegree_mul X_ne_zero hℓ.1.ne_zero, natDegree_X]
    omega
  rw [monicConvPartialSum_of_neg _ _ hneg, mul_zero]

-- At cutoff two, the unit contributes D(1) twice. The term ℓ = X has μ(X) = -1
-- and selects D(0) = 1, so it subtracts one regardless of the value of D(1).
example : divisorSum X 2 = 2 * monicConvPartialSum (fun _ : P => 1) (fun _ => 1) 1 - 1 := by
  have hdiv : {d : P | d.Monic ∧ d ∣ X} = {1, X} := by
    ext d
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hm, h⟩
      rcases irreducible_X.dvd_iff.mp h with hu | ha
      · exact Or.inl (hm.isUnit_iff.mp hu)
      · exact Or.inr (eq_of_monic_of_associated hm monic_X ha.symm)
    · rintro (rfl | rfl)
      · exact ⟨monic_one, one_dvd _⟩
      · exact ⟨monic_X, dvd_rfl⟩
  have hne : (1 : P) ∉ ({X} : Set P) := by
    simp only [Set.mem_singleton_iff]
    intro h
    simpa using congrArg natDegree h
  have hdXX : ((X : P) * X).natDegree = 2 := by
    simp [natDegree_mul X_ne_zero X_ne_zero]
  rw [divisorSum, hdiv, finsum_mem_insert _ hne (Set.finite_singleton _),
    finsum_mem_singleton, monic_divisors_one, finsum_mem_singleton, hdiv,
    finsum_mem_insert _ hne (Set.finite_singleton _), finsum_mem_singleton]
  norm_num [hdXX, irreducible_X.moebius_eq, monicConvPartialSum_zero]
  ring

-- Client of the public theorem at a cutoff where the nonunit Möbius term matters.
example : monicConvShiftedSum (fun _ : P => 1) (fun _ : P => 1) X 2 = divisorSum X 2 := by
  have hfun : (⇑(1 : P →* ℂ)) = fun _ => 1 := funext MonoidHom.one_apply
  simpa only [divisorSum, hfun, MonoidHom.one_apply, mul_one, one_mul] using
    monicConvShiftedSum_eq_of_completelyMultiplicative (1 : P →* ℂ) 1 monic_X 2

end MonicConvolutionShiftedSumTest
