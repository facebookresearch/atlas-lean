/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.RazTalForrelation
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.Complexity.RazTal

open MathlibExt.Complexity MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix

/-! ### The Walsh–Hadamard matrix -/

-- For `n = 1`, `N = 2` and `H_2` has the entries `±1 / √2`, with `-` only at `({0}, {0})`.
example : walshHadamard 1 ∅ ∅ = 1 / Real.sqrt 2 := by
  simp [walshHadamard_apply]

example : walshHadamard 1 ∅ {0} = 1 / Real.sqrt 2 := by
  simp [walshHadamard_apply]

example : walshHadamard 1 {0} {0} = -(1 / Real.sqrt 2) := by
  simp [walshHadamard_apply, neg_div]

-- The rows of `H_2` are orthonormal: the second row has squared norm `1`.
example : ∑ y : Finset (Fin 1), walshHadamard 1 {0} y ^ 2 = 1 := by
  have h2 : ∀ y : Finset (Fin 1), walshHadamard 1 {0} y ^ 2 = 1 / 2 := by
    intro y
    rw [walshHadamard_apply, div_pow, Real.sq_sqrt (by norm_num)]
    have hy : y = ∅ ∨ y = {0} := by
      rcases Finset.eq_empty_or_nonempty y with h | ⟨a, ha⟩
      · exact Or.inl h
      · right
        ext b
        have : a = 0 := Subsingleton.elim a 0
        have : b = 0 := Subsingleton.elim b 0
        subst_vars
        simp [ha]
    rcases hy with rfl | rfl <;> simp
  simp only [h2]
  simp [Finset.sum_const, Finset.card_univ]

/-! ### The variance -/

example : razTalVariance 0 = 0 := razTalVariance_zero

example : 0 < razTalVariance 1 := razTalVariance_pos le_rfl

-- For `n = 1`, `N = 2` and `ε = 1 / (24 ln 2)`.
example : (razTalVariance 1 : ℝ) = 1 / (24 * Real.log 2) := by
  have h : 0 ≤ 1 / (24 * Real.log 2) :=
    div_nonneg zero_le_one (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))
  simp only [razTalVariance, pow_one]
  exact Real.coe_toNNReal _ h

/-! ### Clipping and rounding -/

example : trnc 2 = 1 := by norm_num [trnc]

example : trnc (-3) = -1 := by norm_num [trnc]

example : trnc (1 / 2) = 1 / 2 := by norm_num [trnc]

example : trnc 1 = 1 ∧ trnc (-1) = -1 := by norm_num [trnc]

-- The extreme means give deterministic signs.
example : bitProb 1 true = 1 ∧ bitProb 1 false = 0 := by
  simp [bitProb, BooleanCube.cubeVal]

example : bitProb (-1) true = 0 ∧ bitProb (-1) false = 1 := by
  simp [bitProb, BooleanCube.cubeVal]

-- Mean `1 / 2` gives `+1` with probability `3 / 4` and `-1` with probability `1 / 4`.
example : (bitProb (1 / 2) true).toReal = 3 / 4 ∧ (bitProb (1 / 2) false).toReal = 1 / 4 := by
  simp only [bitProb, BooleanCube.cubeVal]
  rw [ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
  norm_num

example : bitProb 0 true = bitProb 0 false := by
  simp [bitProb, BooleanCube.cubeVal]

-- The mean of the rounded sign is the clipped value, also at a point that needs clipping.
example : (bitProb (trnc 5) true).toReal - (bitProb (trnc 5) false).toReal = 1 :=
  (bitProb_mean (trnc_mem_Icc 5)).trans (by norm_num [trnc])

/-! ### The distribution -/

example : IsProbabilityMeasure (razTalDistribution 3) := inferInstance

example : IsProbabilityMeasure (razTalGaussian 2) := inferInstance

-- For `n = 0` the variance is `0`, so `(X, Y)` is the zero vector and each of the two output bits
-- is a uniform sign: the four samples have mass `1 / 4`.
private theorem measure_pi_dirac_zero {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Measure.pi (fun _ : ι => Measure.dirac (0 : ℝ)) = Measure.dirac (fun _ => (0 : ℝ)) := by
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
  simp only [Set.indicator, Set.mem_pi, Set.mem_univ, forall_const, Pi.one_apply]
  rw [Finset.prod_congr rfl fun i _ => Measure.dirac_apply' _ (hs i)]
  simp only [Set.indicator, Pi.one_apply]
  by_cases h : ∀ i, (0 : ℝ) ∈ s i
  · simp [h]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    classical
    have h1 : ¬ ((fun _ => (0 : ℝ)) ∈ Set.univ.pi s) := fun h' => hi (h' i (Set.mem_univ i))
    have h2 : (if (0 : ℝ) ∈ s i then (1 : ℝ≥0∞) else 0) = 0 := by simp [hi]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) h2]
    simp [h1]

private theorem razTalGaussian_zero :
    razTalGaussian 0 = Measure.dirac ((fun _ => 0), (fun _ => 0)) := by
  unfold razTalGaussian
  rw [razTalVariance_zero, show gaussianReal 0 0 = Measure.dirac 0 from gaussianReal_zero_var 0,
    measure_pi_dirac_zero]
  have hf : Measurable fun x : Finset (Fin 0) → ℝ => (x, walshHadamard 0 *ᵥ x) :=
    measurable_id.prodMk (continuous_const.matrix_mulVec continuous_id).measurable
  rw [Measure.map_dirac' hf]
  have h0 : walshHadamard 0 *ᵥ (fun _ => (0 : ℝ)) = fun _ => 0 := Matrix.mulVec_zero _
  rw [h0]

private theorem razTalMass_zero (w : RazTalWord 0) : razTalMass 0 w = 4⁻¹ := by
  unfold razTalMass
  rw [razTalGaussian_zero, lintegral_dirac]
  simp [bitProb, trnc, BooleanCube.cubeVal]
  rw [← ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
  norm_num

example (w : RazTalWord 0) : razTalDistribution 0 {w} = 4⁻¹ := by
  rw [razTalDistribution_singleton, razTalMass_zero]

end MathlibExtTest.Complexity.RazTal
