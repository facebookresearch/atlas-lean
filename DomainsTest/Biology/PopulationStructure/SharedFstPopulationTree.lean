/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationStructure.SharedFstPopulationTree

@[expose] public section

open MeasureTheory ProbabilityTheory PopulationTree
open scoped unitInterval

-- A deterministic copy is a genuine zero-drift branch, not just a consistent scalar recurrence.
private noncomputable def copyBranch : DriftBranch where
  drift := 0
  transition := Kernel.id
  markov := inferInstance
  mean x := by simp [Kernel.id_apply]
  var_eq x := by simp [Kernel.id_apply, variance_dirac]

example (p : I) : withinMismatch [copyBranch, copyBranch] p = 2 * ((p : ℝ) * (1 - p)) := by
  rw [withinMismatch, (path_moments _ _).2.1]
  simp [survival, copyBranch]

-- With no drift the survival is one and a pair of root draws from p = 1/2 mismatches half the time.
example : withinMismatch [] (⟨1/2, by constructor <;> norm_num⟩ : I) = 1/2 := by
  rw [withinMismatch, (path_moments [] _).2.1]
  norm_num [survival]

-- The normalized formula is not needed to use the unnormalized moment at a monomorphic root.
example (path : List DriftBranch) : withinMismatch path (0 : I) = 0 := by
  rw [withinMismatch, (path_moments path _).2.1]
  simp

-- Swapping private branches leaves the non-shared product expression invariant.
example (l r : List DriftBranch) : 1 - (survival l + survival r) / 2 =
    1 - (survival r + survival l) / 2 := by rw [add_comm (survival l)]

-- At opposite fixed frequencies two independent draws always differ, and cannot both be reference.
example :
    let draw := fun (g : Bool → Bool → ℝ) ↦ ∫ a, ∫ b, g a b
      ∂bernoulliMeasure true false (0 : I) ∂bernoulliMeasure true false (1 : I)
    draw (fun a b ↦ if a && b then 1 else 0) = 0 ∧
      draw (fun a b ↦ if a = b then 0 else 1) = 1 := by
  simpa using allele_draw_probabilities 1 0
