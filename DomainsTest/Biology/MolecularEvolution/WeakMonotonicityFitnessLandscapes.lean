/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.MolecularEvolution.WeakMonotonicityFitnessLandscapes
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Tests for fitness–distance comparisons -/

namespace DomainsTest.Biology.MolecularEvolution.FitnessLandscape

open Domains.Biology.MolecularEvolution.FitnessLandscape MeasureTheory Metric Set

private def score (x : ℝ) : ℝ := 2 - dist x 0

private theorem score_ordered (R : ℝ) : FitnessOrderedOnBall score 0 R :=
  fun ⦃_⦄ _ ⦃_⦄ _ h ↦ sub_le_sub_left h 2

-- A nonzero-radius sphere with positive probability retains its score.
private theorem mean_at_one : sphereMeanFitness (Measure.dirac 1) score 0 1 = 1 := by
  have hmem : (1 : ℝ) ∈ closedBall 0 1 := by norm_num [mem_closedBall, Real.dist_eq]
  have hmass : (Measure.dirac (1 : ℝ)) (sphere 0 (dist (1 : ℝ) 0)) ≠ 0 := by
    rw [Measure.dirac_apply_of_mem (show (1 : ℝ) ∈ sphere 0 (dist (1 : ℝ) 0) from rfl)]
    exact one_ne_zero
  rw [(score_ordered 1).sphereMeanFitness_eq hmem hmass]
  norm_num [score, Real.dist_eq]

-- Every nonempty sphere of radius strictly between zero and one has mass zero under this law.
-- The totalized average is zero there even though the continuous radial score is above one.
private theorem mean_inside_unit (b : ℝ) (hb₀ : 0 < b) (hb₁ : b < 1) :
    sphereMeanFitness (Measure.dirac 1) score 0 b = 0 ∧ 1 < score b := by
  have hnot : (1 : ℝ) ∉ sphere 0 (dist b 0) := by
    simpa [mem_sphere, Real.dist_eq, abs_of_pos hb₀] using (ne_of_gt hb₁ : (1 : ℝ) ≠ b)
  have hnull : (Measure.dirac (1 : ℝ)) (sphere 0 (dist b 0)) = 0 := by
    rw [Measure.dirac_apply, indicator_of_notMem hnot]
  constructor
  · simp only [sphereMeanFitness, Measure.restrict_eq_zero.mpr hnull, average_zero_measure]
  · simpa [score, Real.dist_eq, abs_of_pos hb₀] using (show 1 < 2 - b by linarith)

-- If the comparator is drawn from the landscape law itself and null means are set to zero,
-- comparison fails with probability one at every point strictly between zero and one.
example (b : ℝ) (hb₀ : 0 < b) (hb₁ : b < 1) :
    (Measure.dirac (1 : ℝ)) {a | dist b 0 ≤ dist a 0 →
      sphereMeanFitness (Measure.dirac 1) score 0 a ≤ sphereMeanFitness (Measure.dirac 1) score 0 b}
      = 0 := by
  rw [Measure.dirac_apply]
  apply indicator_of_notMem
  intro h
  have hd : dist b 0 ≤ dist (1 : ℝ) 0 := by
    simpa [Real.dist_eq, abs_of_pos hb₀] using hb₁.le
  have hle := h hd
  rw [mean_at_one, (mean_inside_unit b hb₀ hb₁).1] at hle
  norm_num at hle

-- On a nonnull fitness level that stays inside the order domain the dual calculation is exact.
example : levelMeanDistance (Measure.dirac (1 : ℝ)) score 0 1 = 1 := by
  have hscore : Measurable score :=
    (continuous_const.sub (continuous_id.dist continuous_const)).measurable
  have hmass : (Measure.dirac (1 : ℝ)) {x | score x = score 1} ≠ 0 := by
    rw [Measure.dirac_apply_of_mem (show 1 ∈ {x | score x = score 1} from rfl)]
    exact one_ne_zero
  rw [levelMeanDistance_eq_of_order hscore 0 1 (s := univ)
    (fun _ _ _ _ h ↦ (sub_le_sub_iff_left (2 : ℝ)).mp h) (subset_univ _) hmass]
  norm_num [Real.dist_eq]

/-! ## Appendix 3 conditions on annuli and interval preimages -/

-- The outer boundary belongs, but the inner boundary does not.
example : (2 : ℝ) ∈ distanceShell 0 1 2 ∧ (1 : ℝ) ∉ distanceShell 0 1 2 := by
  norm_num [distanceShell, mem_closedBall, Real.dist_eq]

private noncomputable def twoAtoms : Measure ℝ := Measure.dirac 2 + Measure.dirac (-1)

-- Each of two consecutive annuli contains one of the two atoms. The continuous fitness
-- `min (-x) (4*x)` is uniquely maximized at zero, but the nearer annulus has smaller mean.
example : annularMeanFitness twoAtoms (fun x ↦ min (-x) (4 * x)) 0 0 1 = -4 ∧
    annularMeanFitness twoAtoms (fun x ↦ min (-x) (4 * x)) 0 1 2 = -2 := by
  classical
  norm_num [annularMeanFitness, twoAtoms, Measure.restrict_add, restrict_dirac,
    distanceShell, mem_closedBall, Real.dist_eq, average_eq_integral, integral_dirac]

-- A fitness band, unlike a single level, can contain both points. It then measures the actual
-- mean distance of the two atoms: (2 + 1) / 2.
example : bandMeanDistance twoAtoms (fun x : ℝ ↦ x) 0 (Icc (-1) 2) = 3 / 2 := by
  classical
  have hi (a : ℝ) : Integrable (fun x : ℝ ↦ |x|) (Measure.dirac a) := integrable_dirac (by simp)
  norm_num [bandMeanDistance, twoAtoms, Measure.restrict_add, restrict_dirac,
    average_eq, measureReal_def, integral_add_measure (hi 2) (hi (-1)), integral_dirac,
    Real.dist_eq, ENNReal.toReal_add]

end DomainsTest.Biology.MolecularEvolution.FitnessLandscape
