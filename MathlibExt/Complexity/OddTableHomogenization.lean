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

/-- **A cube table has one odd extension from the positive slice of an extra sign.**
The extension sends $(+,x)$ to $f(x)$ and $(-,x)$ to $-f(-x)$. Every test of its absolute
value has the original average. Its Walsh coefficients without the extra sign retain only
odd degrees of $f$, while those with the extra sign retain only even degrees, without any
change in amplitude.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 5.5(a), p. 134, asks for preservation of the first absolute and
second moments when homogenizing an affine form with a fresh sign. The odd extension for
arbitrary real tables, its uniqueness from the positive slice, its entire absolute-value law and
its two Walsh slices are proved here. -/
theorem odd_table_homogenization {n : ℕ} (f : BoolCube n → ℝ) :
    let neg := fun x : BoolCube n => fun i => !(x i)
    let h := fun (b : Bool) (x : BoolCube n) => if b then f x else -f (neg x)
    (∃! u : Bool → BoolCube n → ℝ,u true=f ∧ ∀ b x,u (!b) (neg x)= -u b x) ∧
      (∀ t : ℝ → ℝ,(𝔼 b,𝔼 x,t |h b x|)=𝔼 x,t |f x|) ∧
      ∀ S : Finset (Fin n),
        (𝔼 b,𝔼 x,h b x*cubeChi n S x)=(if Even S.card then 0 else boolFourierCoeff n f S) ∧
        (𝔼 b,𝔼 x,cubeVal b*(h b x*cubeChi n S x))=
          (if Even S.card then boolFourierCoeff n f S else 0) := by
  classical
  intro neg h
  have invol x : neg (neg x)=x := by funext i; simp [neg]
  have swap (F : BoolCube n → ℝ) : (𝔼 x,F (neg x))=𝔼 x,F x :=
    Fintype.expect_bijective _ (show Function.Involutive neg from invol).bijective _ _
      (fun _ => rfl)
  have both (u : Bool → ℝ) : (𝔼 b,u b)=(u true+u false)/2 := by
    rw [Fintype.expect_eq_sum_div_card]; simp
  have oddH b x : h (!b) (neg x)= -h b x := by cases b <;> simp [h,invol]
  refine ⟨⟨h,⟨rfl,oddH⟩,?_⟩,?_,?_⟩
  · rintro u ⟨slice,oddU⟩; funext b x; cases b
    · have a := oddU true (neg x); simpa [slice,invol,h] using a
    · exact congrFun slice x
  · intro t; rw [both]; simp only [h,ite_true,Bool.false_eq_true,ite_false,abs_neg]
    rw [swap (fun x => t |f x|)]; ring
  · intro S; have ch x : cubeChi n S (neg x)=(-1:ℝ)^S.card*cubeChi n S x := by
      have val i : cubeVal (neg x i)=(-1)*cubeVal (x i) := by dsimp [neg]; cases x i <;> norm_num
      dsimp only [cubeChi]; simp_rw [val,prod_mul_distrib,prod_const]
    have ref : (𝔼 x,f (neg x)*cubeChi n S x)=(-1:ℝ)^S.card*boolFourierCoeff n f S := by
      rw [←swap (fun x => f (neg x)*cubeChi n S x)]
      simp_rw [invol,ch,mul_left_comm (f _),←mul_expect,boolFourierCoeff_eq_expect]
    simp_rw [both]; simp only [h,ite_true,Bool.false_eq_true,ite_false,cubeVal_true,cubeVal_false,
      one_mul,neg_mul,neg_neg,expect_neg_distrib,ref,←boolFourierCoeff_eq_expect,neg_one_pow_eq_ite]
    split_ifs <;> constructor <;> ring

end BooleanCube
