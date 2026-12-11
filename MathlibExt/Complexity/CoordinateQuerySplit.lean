/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

/-- **Average and difference of the two answers at one coordinate.**
Fix a real response on independent fair signs and one coordinate. Its mean over the two
settings retains the Fourier terms avoiding that coordinate. The half-difference between
the positive and negative branches, times the observed sign, gives the remaining terms;
it is also half the change under a flip. Pairing this remainder with the original response
or with itself gives the coordinate influence, the mean squared half-change.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Propositions 2.24 and 2.26, p. 49. -/
theorem coordinate_query_split {n : ℕ} (f : BoolCube n → ℝ) (i : Fin n) :
    let A := fun x : BoolCube n => (f (Function.update x i true)+f (Function.update x i false))/2
    let D := fun x : BoolCube n => (f (Function.update x i true)-f (Function.update x i false))/2
    let L := fun x => f x-A x
    (∀ x, A x = ∑ S with i ∉ S, boolFourierCoeff n f S * cubeChi n S x) ∧
      (∀ x, L x = cubeVal (x i)*D x ∧ L x = (f x-f (flipCoord x i))/2 ∧
        L x = ∑ S with i ∈ S, boolFourierCoeff n f S * cubeChi n S x) ∧
      (𝔼 x, f x * L x) = boolInfluence f i ∧ (𝔼 x, L x ^ 2) = boolInfluence f i := by
  classical
  intro A D L
  have setSelf (x : BoolCube n) : Function.update x i (x i)=x := Function.update_eq_self i x
  have halves x : L x=cubeVal (x i)*D x ∧ L x=(f x-f (flipCoord x i))/2 := by
    dsimp only [L,A,D,flipCoord]; cases h : x i <;> have z := setSelf x <;> rw [h] at z <;>
      simp only [z,Bool.not_false,Bool.not_true,cubeVal] <;> constructor <;> ring
  have coef S : boolFourierCoeff n L S = if i ∈ S then boolFourierCoeff n f S else 0 := by
    rw [show L=(fun x => (f x-f (flipCoord x i))/2) from funext fun x => (halves x).2]
    exact boolFourierCoeff_derivative ..
  have left x : L x=∑ S with i∈S,boolFourierCoeff n f S*cubeChi n S x := by
    rw [← sum_boolFourierCoeff_mul_cubeChi L x]; simp_rw [coef]; simp [ite_mul,sum_filter]
  refine ⟨?_,fun x => ⟨(halves x).1,(halves x).2,left x⟩,?_,?_⟩
  · intro x; have part := sum_filter_add_sum_filter_not univ (fun S : Finset (Fin n) => i∈S)
      (fun S => boolFourierCoeff n f S*cubeChi n S x)
    rw [sum_boolFourierCoeff_mul_cubeChi, ← left] at part; dsimp only [L] at part; linarith
  · rw [expect_mul_eq_sum_boolFourierCoeff_mul,boolInfluence_eq_sum_sq]; simp_rw [coef]
    simp [sum_filter,mul_ite,pow_two]
  · simp_rw [(halves _).2]; rfl

end BooleanCube
