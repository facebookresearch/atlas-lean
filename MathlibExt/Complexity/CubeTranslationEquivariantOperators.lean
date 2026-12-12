/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeConvolution
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset
open scoped BigOperators

/-- **A translation-equivariant real cube operator has a unique convolution kernel.**
For a linear operator on real cube tables, commuting with every translate is equivalent to
convolving every input with a single fixed kernel. That kernel is the response to a point
density at the all-positive vertex. Neither positivity nor preservation of constants is
required of the operator.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Fact 3.25, p. 78, describes translation of a Walsh expansion, and
Theorem 1.27, p. 30, describes convolution in the same coordinates. The classification of
translation-equivariant real linear operators by a unique convolution kernel, read from the
impulse response, is proved here. -/
theorem cube_translation_equivariant_operators {n : ℕ}
    (L : (BoolCube n → ℝ) →ₗ[ℝ] (BoolCube n → ℝ)) :
    let e : BoolCube n := fun _ => true
    let δ := fun x : BoolCube n => if x=e then (2:ℝ)^n else 0
    let tr := fun z (f : BoolCube n → ℝ) x => f (cubeMul x z)
    ((∀ z f,L (tr z f)=tr z (L f)) ↔ ∃! h : BoolCube n → ℝ,∀ f,L f=boolConv f h) ∧
      ∀ h,(∀ f,L f=boolConv f h) → L δ=h := by
  classical
  intro e δ tr
  have one x : cubeMul x e=x := by funext i; dsimp only [cubeMul,e]; cases x i <;> rfl
  have self x : cubeMul x x=e := by funext i; dsimp [cubeMul,e]; cases x i <;> rfl
  have point x y : tr x δ y=if y=x then (2:ℝ)^n else 0 := by
    dsimp only [tr,δ]; have iff : cubeMul y x=e ↔ y=x := by
      constructor
      · intro eq; have a := congrArg (cubeMul · x) eq
        simpa only [cubeMul_cubeMul_self,cubeMul_comm e,one] using a
      · rintro rfl; exact self _
    by_cases h : y=x
    · rw [ite_eq_left (iff.mpr h),ite_eq_left h]
    · rw [ite_eq_right (fun v => h (iff.mp v)),ite_eq_right h]
  have iden h : boolConv δ h=h := by
    funext x; dsimp only [boolConv,δ]; rw [expect_eq_sum_div_two_pow]
    simp_rw [ite_mul,zero_mul]; simp [one]
  have present f : f=∑ y : BoolCube n,(f y/(2:ℝ)^n) • tr y δ := by
    funext x; rw [Finset.sum_apply]; simp only [Pi.smul_apply,smul_eq_mul,point,mul_ite,mul_zero]
    simp
  refine ⟨?_,fun h fit => (fit δ).trans (iden h)⟩; constructor
  · intro comm; have rep f : L f=boolConv f (L δ) := by
      conv_lhs => rw [present f,map_sum]
      simp_rw [map_smul,comm]; funext x; rw [Finset.sum_apply]
      simp only [Pi.smul_apply,smul_eq_mul,tr]
      dsimp only [boolConv]; rw [expect_eq_sum_div_two_pow,sum_div]; apply sum_congr rfl
      intro y _; ring
    refine ⟨L δ,rep,?_⟩; intro h fit; exact ((fit δ).trans (iden h)).symm
  · rintro ⟨h,fit,_⟩ z f; rw [fit,fit,boolConv_comm (tr z f),boolConv_comm f]
    funext x; dsimp only [boolConv,tr]; apply expect_congr rfl; intro y _; congr 2; funext i
    dsimp only [cubeMul]; cases x i <;> cases y i <;> cases z i <;> rfl

end BooleanCube
