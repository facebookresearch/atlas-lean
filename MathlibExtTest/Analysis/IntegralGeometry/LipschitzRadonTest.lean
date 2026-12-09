/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.IntegralGeometry.LipschitzRadon

open MeasureTheory Set MetaMathlibExt
open scoped ENNReal NNReal

-- Use the same witness in an axis direction and an oblique direction.
private theorem witness_two_directions :
    ∃ E : Set (EuclideanSpace ℝ (Fin 2)), NullMeasurableSet E volume ∧
      0 < volume E ∧ volume E < ∞ ∧
      ∀ ξ ∈ ({WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![3 / 5, 4 / 5]} :
        Set (EuclideanSpace ℝ (Fin 2))),
        (∀ t, sectionalVolume E ξ t < ∞) ∧
        ∃ C : ℝ≥0, ∀ a b : ℝ,
          |(sectionalVolume E ξ a).toReal - (sectionalVolume E ξ b).toReal| ≤ C * |a - b| := by
  obtain ⟨E, hE, hpos, hfin, hdirs⟩ := exists_set_lipschitz_radon
  refine ⟨E, hE, hpos, hfin, ?_⟩
  intro ξ hξ
  have hunit : ‖ξ‖ = 1 := by
    rcases (mem_insert_iff.mp hξ) with rfl | hξ
    · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq]
      norm_num [Fin.sum_univ_two]
    · rw [mem_singleton_iff] at hξ
      subst ξ
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq]
      norm_num [Fin.sum_univ_two]
  obtain ⟨hsections, C, hC⟩ := hdirs ξ hunit
  exact ⟨hsections, C, by simpa only [Real.dist_eq] using hC.dist_le_mul⟩

-- Standalone boundary example: conversion to ℝ can hide an infinite section.
private theorem univ_infinite_section :
    let ξ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    sectionalVolume univ ξ 0 = ∞ ∧ (sectionalVolume univ ξ 0).toReal = 0 := by
  dsimp only
  let line (s : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, s]
  have hline : Isometry line := by
    refine Isometry.of_dist_eq fun a b => ?_
    rw [EuclideanSpace.dist_eq, Real.dist_eq]
    simp [line, Fin.sum_univ_two, Real.dist_eq, Real.sqrt_sq_eq_abs]
  have htop : sectionalVolume univ (WithLp.toLp 2 ![1, 0]) 0 = ∞ := by
    have hsub : range line ⊆ {x | inner ℝ x (WithLp.toLp 2 ![1, 0]) = 0} := by
      rintro _ ⟨s, rfl⟩
      simp [line, PiLp.inner_apply, Fin.sum_univ_two]
    refine top_unique (?_ : ∞ ≤ sectionalVolume univ (WithLp.toLp 2 ![1, 0]) 0)
    change ∞ ≤ Measure.euclideanHausdorffMeasure 1 (univ ∩
      {x : EuclideanSpace ℝ (Fin 2) | inner ℝ x (WithLp.toLp 2 ![1, 0]) = 0})
    rw [univ_inter]
    have hvol : (Measure.euclideanHausdorffMeasure 1 : Measure ℝ) = volume := by
      simpa using (InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := ℝ))
    calc
      ∞ = Measure.euclideanHausdorffMeasure 1 (range line) := by
        rw [← image_univ, hline.euclideanHausdorffMeasure_image, hvol, Real.volume_univ]
      _ ≤ _ := measure_mono hsub
  simp [htop]
