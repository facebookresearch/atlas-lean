/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import MathlibExt.NumberTheory.FunctionField.MonicConvolutionShiftedSum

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

-- At cutoff zero the weighted identity has just one term, with weight μ(1) = 1.
example : monicConvShiftedSum (fun _ : P => 1) (fun _ => 1) 1 0 = 1 := by
  have hset : {f : P | f.Monic ∧ f.natDegree ≤ 0} = {1} := by
    ext f
    exact monic_natDegree_le_zero_iff
  have h := weightedMonicConvSum_eq_sum_shifted (fun _ : P => 1) (fun _ => 1) (fun _ => 1) 0
  rw [hset, finsum_mem_singleton, weightedMonicConvSum_zero, monicDirichletConv_one] at h
  simpa using h.symm

-- On the divisor side, d = ℓ = 1 and the unshifted cutoff is also zero.
example : divisorSum 1 0 = 1 := by
  have hset : {d : P | d.Monic ∧ d ∣ 1} = {1} := by
    ext d
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun h => h.1.isUnit_iff.mp (isUnit_of_dvd_one h.2), ?_⟩
    rintro rfl
    exact ⟨monic_one, dvd_rfl⟩
  rw [divisorSum, hset, finsum_mem_singleton, hset, finsum_mem_singleton]
  simp [monicConvPartialSum_zero]

-- The cutoff zero excludes every product divisible by X.
example : monicConvShiftedSum (fun _ : P => 1) (fun _ => 1) X 0 = 0 := by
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

private noncomputable abbrev Y : P := X + C 1

private theorem linear_monic_cases {g : P} (hm : g.Monic) (hd : g.natDegree ≤ 1) :
    g = 1 ∨ g = X ∨ g = Y := by
  by_cases hzero : g.natDegree = 0
  · exact Or.inl (eq_one_of_monic_natDegree_zero hm hzero)
  have hdeg : g.natDegree = 1 := by omega
  have hcoeff := (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (g.coeff 0)
  rw [hm.eq_X_add_C hdeg]
  rcases hcoeff with h | h <;> simp [h]

open Classical in
private noncomputable def smallDivisors (f : P) : Finset P :=
  ({1, X, Y, f} : Finset P).filter (· ∣ f)

private theorem divisor_set_of_small_monic {f : P} (hf : f.Monic) (hdeg : f.natDegree ≤ 2) :
    {d : P | d.Monic ∧ d ∣ f} = smallDivisors f := by
  classical
  ext d
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, smallDivisors, Finset.mem_filter,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hm, hd⟩
    refine ⟨?_, hd⟩
    by_cases h : d.natDegree ≤ 1
    · rcases linear_monic_cases hm h with h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (eq_of_monic_of_dvd_of_natDegree_le hm hf hd (by omega)).symm))
  · rintro ⟨rfl | rfl | rfl | rfl, hd⟩
    · exact ⟨monic_one, hd⟩
    · exact ⟨monic_X, hd⟩
    · exact ⟨monic_X_add_C _, hd⟩
    · exact ⟨hf, hd⟩

-- The public API evaluates the unit and empty-range cases, but not these positive-degree
-- sums. This is the only definition-aware step: convert each range to a finite sum so the
-- regression below can count the terms without unfolding any imported definitions.
private theorem positive_degree_evaluations :
    (∀ {f : P}, f.Monic → f.natDegree ≤ 2 →
      monicDirichletConv (fun _ => 1) (fun _ => 1) f = (smallDivisors f).card) ∧
    (∀ s : Finset P, {g : P | g.Monic ∧ (g.natDegree : ℤ) ≤ 1} = (s : Set P) →
      monicConvPartialSum (fun _ : P => 1) (fun _ => 1) 1 =
        ∑ g ∈ s, monicDirichletConv (fun _ => 1) (fun _ => 1) g) ∧
    (∀ s : Finset P, {g : P | g.Monic ∧ (X : P).natDegree + g.natDegree ≤ 2} = (s : Set P) →
      monicConvShiftedSum (fun _ : P => 1) (fun _ => 1) X 2 =
        ∑ g ∈ s, monicDirichletConv (fun _ => 1) (fun _ => 1) (X * g)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro f hf hdeg
    rw [monicDirichletConv, divisor_set_of_small_monic hf hdeg]
    simp [finsum_mem_finset_eq_sum]
  · intro s hs
    rw [monicConvPartialSum, hs]
    simp only [Finset.mem_coe, finsum_mem_finset_eq_sum]
  · intro s hs
    rw [monicConvShiftedSum, hs]
    simp only [Finset.mem_coe, finsum_mem_finset_eq_sum]

-- For the three shifts 1, X, X+1, the monic divisor counts are 2, 3, and 4.
-- The unshifted partial sum at degree one has counts 1, 2, and 2.
private theorem concrete_values :
    monicConvShiftedSum (fun _ : P => 1) (fun _ => 1) X 2 = 9 ∧ divisorSum X 2 = 9 := by
  classical
  obtain ⟨conv_one_eq_card, partial_eq_sum, shifted_eq_sum⟩ := positive_degree_evaluations
  have hmY : (Y : P).Monic := monic_X_add_C _
  have hdY : (Y : P).natDegree = 1 := natDegree_X_add_C _
  have hXY : (X : P) ≠ Y := by
    intro h
    have he := congrArg (eval 0) h
    simp at he
  have different_degrees {f g : P} (h : f.natDegree ≠ g.natDegree) : f ≠ g :=
    mt (congrArg natDegree) h
  have h1X : (1 : P) ≠ X := different_degrees (by simp)
  have h1Y : (1 : P) ≠ Y := different_degrees (by simp [hdY])
  have hnYX : ¬ (Y : P) ∣ X := fun h =>
    hXY (eq_of_monic_of_dvd_of_natDegree_le hmY monic_X h (by simp [hdY]))
  have hnXY : ¬ (X : P) ∣ Y := fun h =>
    hXY (eq_of_monic_of_dvd_of_natDegree_le monic_X hmY h (by simp [hdY])).symm
  have hnYXX : ¬ (Y : P) ∣ X * X := by
    rintro ⟨q, hq⟩
    have hYroot : eval 1 (Y : P) = 0 := by
      rw [eval_add, eval_X, eval_C]
      decide
    have hh := congrArg (eval 1) hq
    simp [eval_mul, hYroot] at hh
  have hdXX : ((X : P) * X).natDegree = 2 := by
    simp [natDegree_mul X_ne_zero X_ne_zero]
  have hdXY : ((X : P) * Y).natDegree = 2 := by
    simp [natDegree_mul X_ne_zero hmY.ne_zero, hdY]
  have h1XX : (1 : P) ≠ X * X := different_degrees (by simp [hdXX])
  have hXXX : (X : P) ≠ X * X := different_degrees (by simp [hdXX])
  have h1XY : (1 : P) ≠ X * Y := different_degrees (by simp [hdXY])
  have hXXY : (X : P) ≠ X * Y := different_degrees (by simp [hdXY])
  have hYXY : (Y : P) ≠ X * Y := different_degrees (by simp [hdY, hdXY])
  have hsX : smallDivisors (X : P) = {1, X} := by
    simp [smallDivisors, Finset.filter_insert, Finset.filter_singleton, hnYX]
  have hsY : smallDivisors (Y : P) = {1, Y} := by
    simp [smallDivisors, Finset.filter_insert, Finset.filter_singleton, hnXY]
  have hsXX : smallDivisors ((X : P) * X) = {1, X, X * X} := by
    simp [smallDivisors, Finset.filter_insert, Finset.filter_singleton, hnYXX]
  have hsXY : smallDivisors ((X : P) * Y) = {1, X, Y, X * Y} := by
    simp [smallDivisors, Finset.filter_insert, Finset.filter_singleton]
  let conv := monicDirichletConv (fun _ : P => 1) (fun _ => 1)
  have v1 : conv 1 = 1 := by simp [conv, monicDirichletConv_one]
  have vX : conv X = 2 := by
    dsimp only [conv]
    rw [conv_one_eq_card monic_X (by simp), hsX]
    norm_num [Finset.card_insert_of_notMem, h1X]
  have vY : conv Y = 2 := by
    dsimp only [conv]
    rw [conv_one_eq_card hmY (by simp [hdY]), hsY]
    norm_num [Finset.card_insert_of_notMem, h1Y]
  have vXX : conv (X * X) = 3 := by
    dsimp only [conv]
    rw [conv_one_eq_card (monic_X.mul monic_X) hdXX.le, hsXX]
    norm_num [Finset.card_insert_of_notMem, h1X, h1XX, hXXX]
  have vXY : conv (X * Y) = 4 := by
    dsimp only [conv]
    rw [conv_one_eq_card (monic_X.mul hmY) hdXY.le, hsXY]
    norm_num [Finset.card_insert_of_notMem, h1X, h1Y, h1XY, hXY, hXXY, hYXY]
  let s : Finset P := {1, X, Y}
  have hmonics (g : P) : g.Monic ∧ g.natDegree ≤ 1 ↔ g ∈ s := by
    simp only [s, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun h => linear_monic_cases h.1 h.2, ?_⟩
    rintro (rfl | rfl | rfl)
    · exact ⟨monic_one, by simp⟩
    · exact ⟨monic_X, by simp⟩
    · exact ⟨hmY, hdY.le⟩
  have hshift : {g : P | g.Monic ∧ (X : P).natDegree + g.natDegree ≤ 2} = s := by
    ext g
    simp only [Finset.mem_coe, Set.mem_ofPred_eq, ← hmonics, natDegree_X]
    exact and_congr_right fun _ => by omega
  have hpartial : {g : P | g.Monic ∧ (g.natDegree : ℤ) ≤ 1} = s := by
    ext g
    simp only [Finset.mem_coe, Set.mem_ofPred_eq, ← hmonics]
    exact and_congr_right fun _ => by omega
  have vS : monicConvShiftedSum (fun _ : P => 1) (fun _ => 1) X 2 = 9 := by
    rw [shifted_eq_sum s hshift]
    change (∑ g ∈ s, conv (X * g)) = 9
    norm_num [s, Finset.sum_insert, h1X, h1Y, hXY, vX, vXX, vXY]
  have vD : monicConvPartialSum (fun _ : P => 1) (fun _ => 1) 1 = 5 := by
    rw [partial_eq_sum s hpartial]
    change (∑ g ∈ s, conv g) = 5
    norm_num [s, Finset.sum_insert, h1X, h1Y, hXY, v1, vX, vY]
  refine ⟨vS, ?_⟩
  have hdivX : {d : P | d.Monic ∧ d ∣ X} = ({1, X} : Finset P) := by
    rw [divisor_set_of_small_monic monic_X (by simp), hsX]
  have hdivOne : {d : P | d.Monic ∧ d ∣ 1} = ({1} : Finset P) := by
    ext d
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_singleton]
    refine ⟨fun h => h.1.isUnit_iff.mp (isUnit_of_dvd_one h.2), ?_⟩
    rintro rfl
    exact ⟨monic_one, dvd_rfl⟩
  -- The term ℓ = X has μ(X) = -1 and selects D(0) = 1.
  rw [divisorSum, hdivX]
  simp only [Finset.mem_coe, finsum_mem_finset_eq_sum]
  have hnot : (1 : P) ∉ ({X} : Finset P) := by simpa only [Finset.mem_singleton] using h1X
  rw [Finset.sum_insert hnot, Finset.sum_singleton, hdivOne, hdivX]
  simp only [Finset.mem_coe, finsum_mem_finset_eq_sum, Finset.sum_insert hnot, Finset.sum_singleton]
  norm_num [hdXX, irreducible_X.moebius_eq, vD, monicConvPartialSum_zero]

example : monicConvShiftedSum (fun _ : P => 1) (fun _ => 1) X 2 = divisorSum X 2 := by
  have hfun : (⇑(1 : P →* ℂ)) = fun _ => 1 := funext MonoidHom.one_apply
  simpa only [divisorSum, hfun, MonoidHom.one_apply, mul_one, one_mul] using
    monicConvShiftedSum_eq_of_completelyMultiplicative (1 : P →* ℂ) 1 monic_X 2

end MonicConvolutionShiftedSumTest
