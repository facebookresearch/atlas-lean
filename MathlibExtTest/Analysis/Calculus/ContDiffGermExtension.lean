/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import MathlibExt.Analysis.Calculus.ContDiffGermExtension

open Filter
open scoped ContDiff Topology

example : ∃ g : ℝ → ℝ, ContDiff ℝ 1 g ∧ g =ᶠ[𝓝 (1 : ℝ)] (fun x ↦ x⁻¹) := by
  have h : ContDiffOn ℝ 1 (fun x : ℝ ↦ x⁻¹) (Set.Ioi 0) :=
    fun x (hx : 0 < x) ↦ (contDiffAt_inv (𝕜 := ℝ) (ne_of_gt hx)).contDiffWithinAt
  exact h.exists_contDiff_eventuallyEq isOpen_Ioi (show (0 : ℝ) < 1 from zero_lt_one)

example (f : EuclideanSpace ℝ (Fin 0) → ℝ) :
    ∃ g : EuclideanSpace ℝ (Fin 0) → ℝ, ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝 0] f := by
  have heq : f = fun _ ↦ f 0 := funext fun x ↦ congrArg f (Subsingleton.elim x 0)
  rw [heq]
  have h : ContDiffOn ℝ ∞ (fun _ : EuclideanSpace ℝ (Fin 0) ↦ f 0) Set.univ :=
    contDiff_const.contDiffOn
  exact h.exists_contDiff_eventuallyEq isOpen_univ (Set.mem_univ _)
