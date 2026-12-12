/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.CompositeMinimaxVariation

open InformationTheory Set Finset

-- A law common to both families makes the minimax error sum exactly one.
example {X : Type*} [Fintype X] (A B : Set (X → ℝ)) (af : A.Finite) (bf : B.Finite)
    (p : X → ℝ) (pa : p ∈ A) (pb : p ∈ B)
    (ap : ∀ u ∈ A, (∀ i, 0 ≤ u i) ∧ (∑ i, u i) = 1)
    (bp : ∀ u ∈ B, (∀ i, 0 ≤ u i) ∧ (∑ i, u i) = 1) :
    IsLeast {r | ∃ t ∈ Set.Icc (0 : X → ℝ) 1, ∀ u ∈ A, ∀ v ∈ B,
      (∑ i, (u i * t i + v i * (1 - t i))) ≤ r} 1 := by
  obtain ⟨u, _, v, _, hmin, opt⟩ := composite_minimax_variation A B af bf ⟨p, pa⟩ ⟨p, pb⟩ ap bp
  have le := hmin p (subset_convexHull ℝ _ pa) p (subset_convexHull ℝ _ pb)
  simp at le
  have nn := sum_nonneg (s := univ) fun i _ => abs_nonneg (u i - v i)
  have e : 1 - (∑ i, |u i - v i|) / 2 = 1 := by linarith
  rwa [e] at opt
