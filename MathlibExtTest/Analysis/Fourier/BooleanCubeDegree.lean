/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeDegree

open BooleanCube

/-- The zero function has empty Fourier support and hence degree zero. -/
example (n : ℕ) : fourierSupportDegree n (fun _ => 0) = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact (fourierSupportDegree_le_iff n _ 0).2 (multilinearDegreeLE_zero n 0)

/-- A nonzero constant has a nonzero empty coefficient, but degree zero. -/
example (n : ℕ) :
    boolFourierCoeff n (fun _ => 1) ∅ = 1 ∧ fourierSupportDegree n (fun _ => 1) = 0 := by
  refine ⟨boolFourierCoeff_const_empty n 1, Nat.eq_zero_of_le_zero ?_⟩
  have hone : MultilinearDegreeLE n (fun _ => 1) 0 := by
    simpa [booleanDegree_const] using
      (multilinearDegreeLE_indicator (fun _ : BoolCube n => true))
  exact (fourierSupportDegree_le_iff n _ 0).2 hone

/-- The numerical support degree itself is a valid degree bound. -/
example (n : ℕ) (f : BoolCube n → ℝ) :
    MultilinearDegreeLE n f (fourierSupportDegree n f) :=
  (fourierSupportDegree_le_iff n f _).1 le_rfl

/-- A coordinate sign in one dimension has degree one: it satisfies the upper
bound but has a nonzero singleton coefficient, so it cannot have degree zero. -/
example : fourierSupportDegree 1 (fun x => cubeVal (x 0)) = 1 := by
  have hfun : (fun x : BoolCube 1 => cubeVal (x 0)) = cubeChi 1 {0} := by
    funext x
    exact (cubeChi_singleton 1 0 x).symm
  rw [hfun]
  apply le_antisymm
  · exact (fourierSupportDegree_le_iff 1 _ 1).2
      (multilinearDegreeLE_of_dimension_le _ (le_refl 1))
  · have hcoeff : boolFourierCoeff 1 (cubeChi 1 {0}) {0} ≠ 0 := by
      rw [boolFourierCoeff_cubeChi_self]
      exact one_ne_zero
    simpa using card_le_fourierSupportDegree 1 (cubeChi 1 {0}) hcoeff
