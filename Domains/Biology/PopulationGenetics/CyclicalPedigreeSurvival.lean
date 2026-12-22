/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Distributions.Poisson.Basic
public import MathlibExt.Probability.BranchingProcess.GaltonWatson

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Order.IntermediateValue

/-!
# The Poisson branching-process survival probability in the cyclical pedigree

The density in the giant component theorem of Blath, Kadow and Ortgiese (2014) is the
survival probability of the Galton–Watson process with Poisson(2) offspring.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace Domains.Biology.PopulationGenetics.CyclicalPedigree

open MathlibExt.Probability.GaltonWatson

/-- The survival probability of a Poisson(2) Galton–Watson tree started from one individual. -/
noncomputable def survivalProbability : ℝ := 1 - extinctionProb (poissonMeasure 2)

private theorem poisson_two_pgf (s : ℝ) :
    MathlibExt.Probability.pgf id (poissonMeasure 2) s = Real.exp (2 * s - 2) := by
  rw [MathlibExt.Probability.pgf_def, integral_poissonMeasure]
  simp only [id_eq, NNReal.coe_ofNat, smul_eq_mul]
  calc
    (∑' n : ℕ, (Real.exp (-2) * 2 ^ n / (n.factorial : ℝ)) * s ^ n) =
        ∑' n : ℕ, Real.exp (-2) * ((2 * s) ^ n / (n.factorial : ℝ)) := by
      congr with n
      rw [mul_pow]
      ring
    _ = Real.exp (2 * s - 2) := by
      rw [tsum_mul_left, ← congrFun NormedSpace.exp_eq_tsum_div (2 * s),
        ← Real.exp_eq_exp_ℝ, ← Real.exp_add]
      congr 1
      ring

private theorem poisson_two_extinction_mem :
    extinctionProb (poissonMeasure 2) ∈ Ioo (0 : ℝ) (1 / 2) := by
  let f : ℝ → ℝ := fun s => s - Real.exp (2 * s - 2)
  have hcont : Continuous f := by unfold f; fun_prop
  have hzero : f 0 < 0 := by unfold f; simp [Real.exp_pos]
  have hhalf : 0 < f (1 / 2) := by
    unfold f
    rw [show (2 : ℝ) * (1 / 2) - 2 = -1 by norm_num, Real.exp_neg, sub_pos]
    have h := (inv_lt_inv₀ (Real.exp_pos 1) (by norm_num : (0 : ℝ) < 2)).2 Real.exp_one_gt_two
    simpa [one_div] using h
  obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2)
    hcont.continuousOn (show 0 ∈ Icc (f 0) (f (1 / 2)) from ⟨hzero.le, hhalf.le⟩)
  have hfixed : MathlibExt.Probability.pgf id (poissonMeasure 2) s = s := by
    rw [poisson_two_pgf]
    exact (sub_eq_zero.mp hfs).symm
  have hleast := isLeast_extinctionProb (poissonMeasure 2)
  have hq := hleast.1.2
  rw [poisson_two_pgf] at hq
  refine ⟨hq ▸ Real.exp_pos _, (hleast.2 ?_).trans_lt (lt_of_le_of_ne hs.2 ?_)⟩
  · exact ⟨⟨hs.1, hs.2.trans (by norm_num)⟩, hfixed⟩
  · rintro rfl
    exact hhalf.ne' hfs

/-- The Poisson(2) survival probability lies strictly between `1/2` and `1`. -/
theorem survivalProbability_mem : survivalProbability ∈ Ioo (1 / 2 : ℝ) 1 := by
  obtain ⟨hpos, hlt⟩ := poisson_two_extinction_mem
  exact ⟨by dsimp [survivalProbability]; linarith, by dsimp [survivalProbability]; linarith⟩

/-- The Poisson(2) survival probability solves `1 - x = exp (-2x)`. -/
theorem survivalProbability_eq : 1 - survivalProbability = Real.exp (-2 * survivalProbability) := by
  have h := (isLeast_extinctionProb (poissonMeasure 2)).1.2
  rw [poisson_two_pgf] at h
  unfold survivalProbability
  rw [sub_sub_cancel, show (-2 : ℝ) * (1 - extinctionProb (poissonMeasure 2)) =
    2 * extinctionProb (poissonMeasure 2) - 2 by ring]
  exact h.symm

/-- The survival probability is the unique positive solution of `1 - x = exp (-2x)`.
The other real solution is zero. -/
theorem eq_survivalProbability_of_pos_of_eq {x : ℝ} (hx : 0 < x)
    (h : 1 - x = Real.exp (-2 * x)) : x = survivalProbability := by
  have horder (a b : ℝ) (ha : 0 < a) (hab : a < b)
      (hb : 1 - b = Real.exp (-2 * b)) : Real.exp (-2 * a) < 1 - a := by
    have hbpos := ha.trans hab
    have ht : 0 < a / b := div_pos ha hbpos
    have ht' : a / b < 1 := by rwa [div_lt_iff₀ hbpos, one_mul]
    have hmul : a / b * b = a := div_mul_cancel₀ _ hbpos.ne'
    have hconv := strictConvexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (-2 * b))
      (by linarith : (0 : ℝ) ≠ -2 * b) (sub_pos.mpr ht') ht (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one, ← hb] at hconv
    rw [show a / b * (-2 * b) = -2 * a by linear_combination -2 * hmul] at hconv
    linarith
  rcases lt_trichotomy x survivalProbability with hlt | heq | hgt
  · exact False.elim ((horder x survivalProbability hx hlt survivalProbability_eq).ne h.symm)
  · exact heq
  · exact False.elim ((horder survivalProbability x (by linarith [survivalProbability_mem.1])
      hgt h).ne survivalProbability_eq.symm)

/-- The logarithmic size bound has a strictly positive denominator. -/
theorem outsideBound_denominator_pos :
    0 < -Real.log (4 * survivalProbability * (1 - survivalProbability)) := by
  obtain ⟨hl, hu⟩ := survivalProbability_mem
  have hx : 1 / 2 < survivalProbability := hl
  have hy : survivalProbability < 1 := hu
  apply neg_pos.mpr (Real.log_neg ?_ ?_)
  · exact mul_pos (mul_pos (by norm_num) (by linarith)) (sub_pos.mpr hy)
  · nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hx.ne')]

end Domains.Biology.PopulationGenetics.CyclicalPedigree
