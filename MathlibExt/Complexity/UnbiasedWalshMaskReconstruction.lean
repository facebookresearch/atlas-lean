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

/-- **Inverse visibility gives the unique least-error unbiased Walsh reconstruction.**
Draw a coordinate mask from a positive finite law independently of the uniform input. A mask
estimator may use only Walsh frequencies within its mask. Suppose each nonzero coefficient
of $f$ has positive visibility $v_S$. To reconstruct $f$ unbiasedly, use $\widehat f(S)/v_S$
on visible masks and zero otherwise. The mean squared error is minimal, and the excess error
of any other unbiased estimator equals its mean squared distance from this one.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 3.28, p. 88, considers averaging a table over unobserved
coordinates. The minimum-risk unbiased reconstruction when the observed coordinate set is itself
random, using inverse frequency visibility, is proved here for real scores. -/
theorem unbiased_walsh_mask_reconstruction {n : ℕ} {I : Type*} [Fintype I]
    (mask : I → Finset (Fin n))
    (p : I → ℝ) (hp : ∀ i, 0 < p i) (mass : ∑ i, p i = 1) (f : BoolCube n → ℝ)
    (vis : ∀ S, boolFourierCoeff n f S ≠ 0 → ∃ i, S ⊆ mask i) :
    let c := boolFourierCoeff n f
    let V := fun S : Finset (Fin n) => ∑ i,if S ⊆ mask i then p i else 0
    let C := fun i S => if S ⊆ mask i then c S/V S else 0
    let H := fun i (x : BoolCube n) => ∑ S,C i S*cubeChi n S x
    let ok := fun (g : I → BoolCube n → ℝ) => (∀ i S, ¬ S ⊆ mask i → boolFourierCoeff n (g i) S=0) ∧
      ∀ x,(∑ i,p i*g i x)=f x
    let energy := fun (g : I → BoolCube n → ℝ) => ∑ i,p i*(𝔼 x,(g i x-f x)^2)
    ok H ∧ energy H=(∑ S,c S^2/V S)-(𝔼 x,f x^2) ∧ ∀ g,ok g →
      energy g=energy H+(∑ i,p i*(𝔼 x,(g i x-H i x)^2)) ∧ (energy g=energy H ↔ g=H) := by
  classical
  intro c V C H ok energy
  have coeff i S : boolFourierCoeff n (H i) S=C i S := boolFourierCoeff_sum_mul_cubeChi ..
  have pos S (nz : c S≠0) : 0 < V S := by
    obtain ⟨i,h⟩ := vis S nz
    have bound := single_le_sum (s := univ) (f := fun j => if S ⊆ mask j then p j else 0)
      (fun j _ => by split_ifs <;> first | exact (hp j).le | exact le_rfl) (mem_univ i)
    simpa only [ite_eq_left h] using (lt_of_lt_of_le (by simp [h,hp]) bound)
  have first S : (∑ i,p i*C i S)=c S := by
    have eq i : p i*C i S=(if S ⊆ mask i then p i else 0)*(c S/V S) := by
      dsimp [C]; split_ifs <;> ring
    simp_rw [eq,←sum_mul]; change V S*(c S/V S)=c S
    by_cases z : c S=0
    · simp [z]
    · field_simp [(pos S z).ne']
  have hOk : ok H := by
    refine ⟨fun i S h => by rw [coeff]; simp [C,h],?_⟩; intro x
    dsimp only [H]; simp_rw [mul_sum,←mul_assoc]; rw [sum_comm]; simp_rw [←sum_mul,first]
    exact sum_boolFourierCoeff_mul_cubeChi f x
  have avg (g : I → BoolCube n → ℝ) (hg : ok g) S : (∑ i,p i*boolFourierCoeff n (g i) S)=c S := by
    simp_rw [boolFourierCoeff_eq_sum_div_two_pow,mul_div_assoc',mul_sum,←mul_assoc,←sum_div]
    rw [sum_comm]; simp_rw [←sum_mul,hg.2]; exact (boolFourierCoeff_eq_sum_div_two_pow f S).symm
  have cross (g : I → BoolCube n → ℝ) (hg : ok g) :
      (∑ i,p i*(𝔼 x,g i x*H i x))=∑ S,c S^2/V S := by
    simp_rw [expect_mul_eq_sum_boolFourierCoeff_mul,coeff,mul_sum]; rw [sum_comm]
    apply sum_congr rfl; intro S _
    have e i : p i*(boolFourierCoeff n (g i) S*C i S)=
        (p i*boolFourierCoeff n (g i) S)*(c S/V S) := by
      dsimp [C]; split_ifs with h
      · ring
      · rw [hg.1 i S h]; ring
    simp_rw [e,←sum_mul,avg g hg]; ring
  have tg (g : I → BoolCube n → ℝ) (hg : ok g) : (∑ i,p i*(𝔼 x,g i x*f x))=𝔼 x,f x^2 := by
    simp_rw [mul_expect,←expect_sum_comm,←mul_assoc,←sum_mul,hg.2,sq]
  let E := fun g : I → BoolCube n → ℝ => ∑ i,p i*(𝔼 x,g i x^2)
  have diff g h : (∑ i,p i*(𝔼 x,(g i x-h i x)^2))=E g+(E h)-2*(∑ i,p i*(𝔼 x,g i x*h i x)) := by
    have e i x : (g i x-h i x)^2=g i x^2+h i x^2-2*(g i x*h i x) := by ring
    simp_rw [e,expect_sub_distrib,expect_add_distrib,←mul_expect,mul_sub,mul_add,
      sum_sub_distrib,sum_add_distrib]
    dsimp only [E]; congr 1; rw [mul_sum]; apply sum_congr rfl; intro i _; ring
  have Ef : E (fun _ => f)=(𝔼 x,f x^2) := by dsimp [E]; rw [←sum_mul,mass,one_mul]
  have Efit : E H=∑ S,c S^2/V S := by simpa only [E,sq] using cross H hOk
  refine ⟨hOk,?_,?_⟩
  · dsimp only [energy]; rw [diff H (fun _ => f),Ef,tg H hOk,Efit]; ring
  · intro g hg; have eq : energy g=energy H+(∑ i,p i*(𝔼 x,(g i x-H i x)^2)) := by
      dsimp only [energy]
      rw [diff g (fun _ => f),diff H (fun _ => f),diff g H,Ef,tg g hg,
        tg H hOk,cross g hg,Efit]; ring
    refine ⟨eq,?_⟩
    rw [eq,add_eq_left,sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (hp i).le
      (by rw [expect_eq_sum_div_two_pow]; positivity)]
    constructor
    · intro all; funext i x; have h := (mul_eq_zero.mp (all i (mem_univ _))).resolve_left (hp i).ne'
      rw [expect_eq_sum_div_two_pow,div_eq_zero_iff] at h
      have v := (sum_eq_zero_iff_of_nonneg fun y _ => sq_nonneg (g i y-H i y)).mp
        (h.resolve_right (by positivity)) x (mem_univ _)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp v)
    · rintro rfl; simp

end BooleanCube
