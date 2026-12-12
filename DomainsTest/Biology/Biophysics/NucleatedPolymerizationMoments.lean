/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Biophysics.NucleatedPolymerizationMoments

open WantedExt.Biology.NucleatedPolymerizationMomentsWanted

example (f : ℝ → ℤ → ℝ) :
    ¬ (reduced_moment_model ∅ 1 1 0 0 0 0 0 0).1 f := by
  intro h
  have hSize := ((reduced_moment_model ∅ 1 1 0 0 0 0 0 0).2 f).mp h
  exact (by decide : ¬ (2 : ℤ) ≤ 1) hSize.1

example : (reduced_moment_model Set.univ 2 3 0 0 0 0 0 0).1 (fun _ _ => 0) := by
  apply ((reduced_moment_model Set.univ 2 3 0 0 0 0 0 0).2 _).mpr
  refine ⟨by decide, by decide, le_refl 0, le_refl 0, le_refl 0, le_refl 0, le_refl 0,
    le_refl 0, ?_⟩
  intro t _
  have hNumber : numberConcentration (fun _ _ => 0) = (fun _ => 0) := by
    funext s
    simp [numberConcentration]
  have hMass : massConcentration (fun _ _ => 0) = (fun _ => 0) := by
    funext s
    simp [massConcentration]
  simp [numberConcentration, massConcentration, freeMonomerConcentration]
  rw [hNumber, hMass]
  exact ⟨hasDerivAt_const t 0, hasDerivAt_const t 0⟩
