/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.ModelDataVarietyDistance

/-! # A constant observable and a polynomial steady-state constraint -/

@[expose] public section

open Set MvPolynomial SystemsBiology SteadyStateModel

namespace ModelDataVarietyDistanceTest

noncomputable section

-- One free parameter, one state satisfying x = 0, and one constant output.
private def constantModel (a : ℝ) : SteadyStateModel 1 1 1 1 :=
  ⟨fun _ ↦ X (.inr 0), fun _ ↦ C a⟩

private def point (p x y : ℝ) : Point 1 1 1 := Sum.elim (Sum.elim (fun _ ↦ p) (fun _ ↦ x))
  (fun _ ↦ y)

private def noiseScale : Fin 1 → Ioi (0 : ℝ) := fun _ ↦ ⟨2, by norm_num⟩

example (p x y a : ℝ) : point p x y ∈ (constantModel a).modelVariety ↔ x = 0 ∧ y = a := by
  simp [modelVariety, constantModel, point]

-- Fitting observations 5 with predictions fixed at 2 and standard deviation 2 costs 9/4.
example : (constantModel 2).squaredDistance noiseScale (fun _ ↦ 5) = 9 / 4 := by
  let z := point 7 0 2
  have hz : z ∈ (constantModel 2).modelVariety := by simp [z, point, modelVariety, constantModel]
  have hmin : IsMinOn (fun w : Point 1 1 1 ↦ residualSq noiseScale (fun _ ↦ 5) (w ∘ Sum.inr))
      (constantModel 2).modelVariety z := by
    apply isMinOn_iff.mpr
    intro w hw
    have hobs : ∀ i : Fin 1, w (.inr i) = 2 := by simpa [constantModel] using hw.2
    simp [z, point, residualSq, hobs]
  rw [squaredDistance_eq_of_isMinOn _ _ _ hz hmin]
  norm_num [residualSq, z, point, noiseScale]

-- Both models fit the same data exactly even though their constraints on the state differ.
example : ∃ M : SteadyStateModel 1 1 1 1,
    M.modelVariety ≠ (constantModel 2).modelVariety ∧
      M.squaredDistance noiseScale (fun _ ↦ 2) =
        (constantModel 2).squaredDistance noiseScale (fun _ ↦ 2) := by
  let M : SteadyStateModel 1 1 1 1 := ⟨fun _ ↦ 0, fun _ ↦ C 2⟩
  have hfree (x : ℝ) : point 0 x 2 ∈ M.modelVariety := by simp [modelVariety, M, point]
  have hfixed : point 0 0 2 ∈ (constantModel 2).modelVariety := by
    simp [modelVariety, constantModel, point]
  refine ⟨M, ?_, ?_⟩
  · intro h
    have hbad := hfree 1
    rw [h] at hbad
    simpa [modelVariety, constantModel, point] using hbad
  · rw [M.squaredDistance_zero_of_inter noiseScale ⟨_, hfree 0, rfl⟩,
      (constantModel 2).squaredDistance_zero_of_inter noiseScale ⟨_, hfixed, rfl⟩]

end

end ModelDataVarietyDistanceTest
