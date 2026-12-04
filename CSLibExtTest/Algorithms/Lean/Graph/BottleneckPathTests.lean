/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.BottleneckPath

open SimpleGraph
open Cslib.Algorithms.Lean.MinimumSpanningTree

namespace Cslib.Algorithms.Lean.MinimumSpanningTree.Tests

private abbrev K₃ : SimpleGraph (Fin 3) := ⊤

private def tiedWeights : K₃.edgeSet → ℝ := fun _ ↦ -4

private theorem adj₀₁ : K₃.Adj 0 1 := by simp [K₃]

private theorem adj₁₂ : K₃.Adj 1 2 := by simp [K₃]

private def walk₀₂ : K₃.Walk 0 2 :=
  Walk.cons adj₀₁ (Walk.cons adj₁₂ Walk.nil)

example : walkBottleneck tiedWeights (Walk.nil : K₃.Walk 0 0) = ⊥ := by simp

example : walkBottleneck tiedWeights walk₀₂ = ((-4 : ℝ) : WithBot ℝ) := by
  have h₁ : edgeWeight tiedWeights s(0, 1) = -4 :=
    edgeWeight_apply tiedWeights ⟨s(0, 1), adj₀₁⟩
  have h₂ : edgeWeight tiedWeights s(1, 2) = -4 :=
    edgeWeight_apply tiedWeights ⟨s(1, 2), adj₁₂⟩
  simp [walk₀₂, h₁, h₂]

example : (weightAtMost K₃ tiedWeights (-4)).Adj 0 1 := by
  change s(0, 1) ∈ (weightAtMost K₃ tiedWeights (-4)).edgeSet
  apply mem_edgeSet_weightAtMost.mpr
  refine ⟨adj₀₁, ?_⟩
  exact (show edgeWeight tiedWeights s(0, 1) = -4 from
    edgeWeight_apply tiedWeights ⟨s(0, 1), adj₀₁⟩).le

example : ¬ (weightAtMost K₃ tiedWeights (-5)).Adj 0 1 := by
  intro h
  change s(0, 1) ∈ (weightAtMost K₃ tiedWeights (-5)).edgeSet at h
  have hw := (mem_edgeSet_weightAtMost.mp h).2
  rw [show edgeWeight tiedWeights s(0, 1) = -4 from
    edgeWeight_apply tiedWeights ⟨s(0, 1), adj₀₁⟩] at hw
  norm_num at hw

example {T : SimpleGraph (Fin 3)} (hmin : IsMinimumSpanningTree tiedWeights T)
    (p : T.Walk 0 2) (hp : p.IsPath) : walkBottleneck tiedWeights p ≤ ((-4 : ℝ) : WithBot ℝ) := by
  have h₁ : edgeWeight tiedWeights s(0, 1) = -4 :=
    edgeWeight_apply tiedWeights ⟨s(0, 1), adj₀₁⟩
  have h₂ : edgeWeight tiedWeights s(1, 2) = -4 :=
    edgeWeight_apply tiedWeights ⟨s(1, 2), adj₁₂⟩
  simpa [walk₀₂, h₁, h₂] using walkBottleneck_minimum_spanning_tree hmin hp walk₀₂

end Cslib.Algorithms.Lean.MinimumSpanningTree.Tests
