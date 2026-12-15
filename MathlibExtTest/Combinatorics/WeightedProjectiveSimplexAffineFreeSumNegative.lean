/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.WeightedProjectiveSimplexAffineFreeSumNegative
import MathlibExt.Combinatorics.WeightedProjectiveSimplexIDPIdpReflexiveFloorCharacterization
import MathlibExt.Combinatorics.WeightedProjectiveSimplexIDPWeightedSimplexHStarFormula
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-! # Tests for affine free sums of weighted simplices at the negative weight vertex -/

open MetaMathlibExt Polynomial

-- The negative weight vertex of the weights `(2, 3)` is `(-2, -3)`.
example : negativeWeightVertex ![2, 3] = ![-2, -3] := by
  funext i
  fin_cases i <;> simp [negativeWeightVertex]

-- For `q = p = (1)`, so that `Δ_(1,q) = Δ_(1,p) = [-1, 1]` and `v₀ = -1`, the free sum is the
-- triangle with vertices `(-1, 0)`, `(1, 0)` and `(0, 2)`; the last is the vertex `e_1 - v₀`.
example : (Sum.elim ![0] ![2] : Fin 1 ⊕ Fin 1 → ℝ) ∈
    affineFreeSum (weightedSimplex ![1]) (weightedSimplex ![1]) (negativeWeightVertex ![1]) := by
  refine subset_convexHull ℝ _
    (Or.inr ⟨Pi.single 0 1, subset_convexHull ℝ _ (Or.inl ⟨0, rfl⟩), ?_⟩)
  funext o
  rcases o with i | j
  · fin_cases i
    simp
  · fin_cases j
    norm_num [negativeWeightVertex]

-- The triangle lies in the half-plane `b ≥ 0`, as `Δ_(1,p) - v₀ = [0, 2]`, so `(0, -1)` is not
-- in it.
example : (Sum.elim ![0] ![-1] : Fin 1 ⊕ Fin 1 → ℝ) ∉
    affineFreeSum (weightedSimplex ![1]) (weightedSimplex ![1]) (negativeWeightVertex ![1]) := by
  have hQ : weightedSimplex ![1] ⊆ {y | -1 ≤ y 0} := by
    refine convexHull_min ?_ ?_
    · rintro y (⟨i, rfl⟩ | hy)
      · fin_cases i
        simp
      · rw [Set.mem_singleton_iff] at hy
        subst hy
        simp
    · intro x hx y hy a b ha hb hab
      simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
      nlinarith
  have hF : affineFreeSum (weightedSimplex ![1]) (weightedSimplex ![1])
      (negativeWeightVertex ![1]) ⊆ {y | 0 ≤ y (Sum.inr 0)} := by
    refine convexHull_min ?_ ?_
    · rintro y (⟨x, -, rfl⟩ | ⟨z, hz, rfl⟩)
      · simp
      · have h := hQ hz
        simp only [Set.mem_ofPred_eq] at h
        simp only [Set.mem_ofPred_eq, Sum.elim_inr, Pi.sub_apply, negativeWeightVertex]
        norm_num
        linarith
    · intro x hx y hy a b ha hb hab
      simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
      nlinarith
  intro h
  have := hF h
  norm_num at this

-- The segment `Δ_(1,(1)) = [-1, 1]` and the triangle `Δ_(1,(1,1))` are reflexive: their weights
-- divide `2` and `3`.
private theorem isReflexive_one_test : IsReflexive (weightedSimplex ![1]) :=
  (reflexive_iff_weight_dvd ![1] (by decide)).2 (by decide)

private theorem isReflexive_one_one_test : IsReflexive (weightedSimplex ![1, 1]) :=
  (reflexive_iff_weight_dvd ![1, 1] (by decide)).2 (by decide)

-- Both are IDP: with all weights equal to `1`, the floor criterion asks nothing, as no `b`
-- satisfies `1 ≤ b < 1`.
private theorem hasIDP_one_test : HasIDP (weightedSimplex ![1]) :=
  (idp_reflexive_floor_characterization ![1] (by decide) isReflexive_one_test).2
    fun j b hb hbj _ => by
      fin_cases j
      simp at hbj
      omega

private theorem hasIDP_one_one_test : HasIDP (weightedSimplex ![1, 1]) :=
  (idp_reflexive_floor_characterization ![1, 1] (by decide) isReflexive_one_one_test).2
    fun j b hb hbj _ => by
      fin_cases j <;> simp at hbj <;> omega

-- Their `h*`-polynomials `1 + z` and `1 + z + z²` are unimodal.
private theorem isHStarUnimodal_one_test : IsHStarUnimodal (weightedSimplex ![1]) := by
  have h := weightedSimplex_hStar_formula [1] (by simp)
  have e : ([1] : List ℕ).get = ![1] := by
    funext i
    fin_cases i
    rfl
  rw [weightedSimplexList, e] at h
  have hf : hStarFormula [1] = 1 + X := by
    rw [hStarFormula, show ([1] : List ℕ).sum + 1 = 2 from rfl]
    simp [Finset.sum_range_succ, weightStatistic]
  rw [hf] at h
  refine ⟨1 + X, h, 1, ?_, fun i j hij hj => ?_, fun i j hi hij hj => ?_⟩
  · exact le_natDegree_of_ne_zero (n := 1) (by simp [coeff_one, coeff_X])
  · interval_cases j <;> interval_cases i <;> simp [coeff_one, coeff_X]
  · have hdeg : (1 + X : Polynomial ℤ).natDegree ≤ 1 :=
      natDegree_le_iff_coeff_eq_zero.mpr fun N hN => by
        simp only [coeff_add, coeff_one, coeff_X]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
    obtain rfl : j = 1 := by have := hj.trans hdeg; omega
    obtain rfl : i = 1 := by omega
    exact le_rfl

private theorem isHStarUnimodal_one_one_test : IsHStarUnimodal (weightedSimplex ![1, 1]) := by
  have h := weightedSimplex_hStar_formula [1, 1] (by simp)
  have e : ([1, 1] : List ℕ).get = ![1, 1] := by
    funext i
    fin_cases i <;> rfl
  rw [weightedSimplexList, e] at h
  have hf : hStarFormula [1, 1] = 1 + X + X ^ 2 := by
    rw [hStarFormula, show ([1, 1] : List ℕ).sum + 1 = 3 from rfl]
    simp [Finset.sum_range_succ, weightStatistic]
  rw [hf] at h
  have hdeg : (1 + X + X ^ 2 : Polynomial ℤ).natDegree ≤ 2 :=
    natDegree_le_iff_coeff_eq_zero.mpr fun N hN => by
      simp only [coeff_add, coeff_one, coeff_X, coeff_X_pow]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      simp
  refine ⟨1 + X + X ^ 2, h, 1, ?_, fun i j hij hj => ?_, fun i j hi hij hj => ?_⟩
  · exact (by norm_num : 1 ≤ 2).trans
      (le_natDegree_of_ne_zero (n := 2) (by simp [coeff_one, coeff_X, coeff_X_pow]))
  · interval_cases j <;> interval_cases i <;> simp [coeff_one, coeff_X, coeff_X_pow]
  · have hj' := hj.trans hdeg
    interval_cases j <;> interval_cases i <;> simp [coeff_one, coeff_X, coeff_X_pow]

-- The theorem for `q = (1)` and `p = (1, 1)`: the free sum of the segment `[-1, 1]` and the
-- triangle `Δ_(1,(1,1))`, at its vertex `(-1, -1)`, is a reflexive, IDP and `h*`-unimodal
-- tetrahedron in `ℝ³`.
example : IsReflexive (affineFreeSum (weightedSimplex ![1]) (weightedSimplex ![1, 1])
      (negativeWeightVertex ![1, 1])) ∧
    HasIDP (affineFreeSum (weightedSimplex ![1]) (weightedSimplex ![1, 1])
      (negativeWeightVertex ![1, 1])) ∧
    IsHStarUnimodal (affineFreeSum (weightedSimplex ![1]) (weightedSimplex ![1, 1])
      (negativeWeightVertex ![1, 1])) :=
  affineFreeSum_reflexive_idp_hStarUnimodal ![1] ![1, 1] isReflexive_one_test
    isReflexive_one_one_test hasIDP_one_test hasIDP_one_one_test isHStarUnimodal_one_test
    isHStarUnimodal_one_one_test
