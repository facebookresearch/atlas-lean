/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.LatentTreeKestenStigum
import Mathlib.Tactic.NormNum

/-! # Small dyadic trees and endpoint conventions -/

@[expose] public section

open LatentTree MeasureTheory ProbabilityTheory

example (T : BalancedTree 0) (z : Option (Edge 0) → ℝ) (i : Fin 0 → Bool) :
    gaussianLeaf T z i = z none := by simp [gaussianLeaf]

example {h : ℕ} (T : BalancedTree h) (w : Edge h → ℝ) :
    SameTopology T { T with weight := w } := by intro i j l; rfl

example : ¬ 1 < 2 * Real.exp (-2 * Real.log (Real.sqrt 2)) := by
  rw [one_lt_amplification_iff]
  exact lt_irrefl _

example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {Y Z : Ω → ℝ} (hY : MemLp Y 2 μ) (hZ : MemLp Z 2 μ) (hYY : covariance Y Y μ = 1)
    (hc : covariance Z Y μ = 16 / 25) :
    covariance (fun ω => (Y ω + Z ω) / (2 * (4 / 5 : ℝ))) Y μ = 41 / 40 := by
  have h := covariance_parent_estimator_child hY hZ (ρ := 4 / 5) (by norm_num) (by norm_num)
    hYY (by norm_num at hc ⊢; exact hc)
  norm_num at h ⊢
  exact h.1
