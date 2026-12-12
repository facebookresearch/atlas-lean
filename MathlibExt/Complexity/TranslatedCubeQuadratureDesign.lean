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

/-- **Balanced differences characterize equality for random-translate cube quadrature.**
Sample a uniform translate of a nonempty $m$-point set in a cube of size $N>1$. Among
centered tables of mean square one, the worst variance of the sample mean is the largest
squared nonconstant character average on the set, attained by a character. It is at least
$(N-m)/(m(N-1))$. Equality holds exactly when every nonidentity shift gives the same
number of ordered pairs of sample sites differing by that shift.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 6.29, p. 167, asks about fooling translation-closed test
families by convolution. For a random translate of a finite sample set the sharp worst-case
variance and the equality criterion for its universal size lower bound via constant nonidentity
difference counts are proved here. -/
theorem translated_cube_quadrature_design {n : ℕ} (hn : 0 < n) (A : Finset (BoolCube n))
    (active : A.Nonempty) :
    let N := (2:ℝ)^n; let m := (A.card:ℝ)
    let z : BoolCube n := fun _ => true
    let est := fun (f : BoolCube n → ℝ) x => (∑ y∈A,f (cubeMul x y))/m
    let V := fun f => 𝔼 x,(est f x)^2
    let c := fun S : Finset (Fin n) => (∑ y∈A,cubeChi n S y)/m
    let D := fun x : BoolCube n => (A.filter fun y => cubeMul x y∈A).card
    ∃ T : Finset (Fin n),T≠∅ ∧ IsGreatest {v | ∃ f : BoolCube n → ℝ,(𝔼 x,f x)=0 ∧
        (𝔼 x,f x^2)=1 ∧ V f=v} (c T^2) ∧
      (N-m)/(m*(N-1))≤c T^2 ∧
      (c T^2=(N-m)/(m*(N-1)) ↔ ∀ x y,x≠z → y≠z → D x=D y) := by
  classical
  intro N m z est V c D
  let B := (univ : Finset (Finset (Fin n))).erase ∅
  have mp : 0<m := by dsimp only [m]; exact_mod_cast active.card_pos
  have np : 1<N := one_lt_pow₀ (by norm_num) hn.ne'
  have N0 : 0<N := zero_lt_one.trans np
  have mem S : S∈B ↔ S≠∅ := by simp [B]
  have bn : B.Nonempty := ⟨{⟨0,hn⟩},(mem _).mpr (by simp)⟩
  have card : (B.card:ℝ)=N-1 := by
    have one : 1≤(univ : Finset (Finset (Fin n))).card := card_pos.mpr univ_nonempty
    dsimp only [B,N]; rw [card_erase_of_mem (mem_univ _),Nat.cast_sub one,card_univ,
      Fintype.card_finset,Fintype.card_fin]; push_cast; ring
  let p := fun x : BoolCube n => if x∈A then N/m else 0
  have coeff S : boolFourierCoeff n p S=c S := by
    rw [boolFourierCoeff_eq_sum_div_two_pow]; dsimp only [p,c]
    simp_rw [ite_mul,zero_mul,←sum_filter]
    simp only [filter_mem_eq_inter,univ_inter,←mul_sum]
    change (N/m*_)/N=_; field_simp
  have c0 : c ∅=1 := by simp [c,m,active.card_pos.ne']
  have conv f : est f=boolConv p f := by
    funext x; dsimp only [est,boolConv]; rw [expect_eq_sum_div_two_pow]
    dsimp only [p]; simp_rw [ite_mul,zero_mul,←sum_filter]
    simp only [filter_mem_eq_inter,univ_inter,←mul_sum]
    change _=(N/m*_)/N; field_simp
  have spectral f : V f=∑ S,c S^2*(boolFourierCoeff n f S)^2 := by
    dsimp only [V]; rw [conv,expect_sq_eq_sum_boolFourierCoeff_sq]
    simp_rw [boolFourierCoeff_boolConv,coeff,mul_pow]
  have power : (∑ S∈B,c S^2)=N/m-1 := by
    have total := expect_sq_eq_sum_boolFourierCoeff_sq p; simp_rw [coeff] at total
    rw [←sum_erase_add _ _ (mem_univ ∅),c0,one_pow] at total
    rw [expect_eq_sum_div_two_pow] at total
    have cell x : p x^2=if x∈A then (N/m)^2 else 0 := by
      by_cases e : x∈A <;> simp [p,e]
    simp_rw [cell] at total; rw [←sum_filter] at total
    simp only [filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul] at total
    change m*(N/m)^2/N=(∑ S∈B,c S^2)+1 at total
    field_simp [mp.ne',N0.ne'] at total ⊢; nlinarith only [total,mul_pos mp N0]
  obtain ⟨T,hT,maxT⟩ := exists_max_image B (fun S => c S^2) bn
  have upper f (mean : (𝔼 x,f x)=0) (unit : (𝔼 x,f x^2)=1) : V f≤c T^2 := by
    rw [spectral,←sum_erase_add _ _ (mem_univ ∅),←expect_eq_boolFourierCoeff_empty,mean]
    simp only [zero_pow (by decide : 2≠0),mul_zero,add_zero]
    have h := expect_sq_eq_sum_boolFourierCoeff_sq f
    rw [←sum_erase_add _ _ (mem_univ ∅),←expect_eq_boolFourierCoeff_empty,mean,unit] at h
    change (∑ S∈B,_)≤_
    calc _ ≤ ∑ S∈B,c T^2*boolFourierCoeff n f S^2 :=
           sum_le_sum fun S hs => mul_le_mul_of_nonneg_right (maxT S hs) (sq_nonneg _)
         _ = _ := by
           rw [←mul_sum]; simp only [zero_pow (by decide : 2≠0),add_zero] at h; rw [←h,mul_one]
  have avg := sum_le_sum (s := B) (fun S hs => maxT S hs)
  rw [sum_const,nsmul_eq_mul,card,power] at avg
  have lower : (N-m)/(m*(N-1))≤c T^2 := by
    apply (div_le_iff₀ (mul_pos mp (sub_pos.mpr np))).mpr
    field_simp [mp.ne'] at avg; nlinarith only [avg]
  have flat : c T^2=(N-m)/(m*(N-1)) ↔ ∀ S∈B,c S^2=c T^2 := by
    rw [←sum_eq_sum_iff_of_le (fun S hs => maxT S hs),sum_const,nsmul_eq_mul,card,power]
    field_simp [mp.ne',(sub_pos.mpr np).ne']
    constructor <;> intro v <;> linarith only [v]
  let K := boolConv p p
  have corr S : boolFourierCoeff n K S=c S^2 := by rw [boolFourierCoeff_boolConv,coeff,sq]
  have value x : K x=(D x:ℝ)*(N/m)^2/N := by
    dsimp only [K,boolConv]; rw [expect_eq_sum_div_two_pow]; congr 1
    have term y : p y*p (cubeMul x y)=if y∈A ∧ cubeMul x y∈A then (N/m)^2 else 0 := by
      by_cases a : y∈A <;> by_cases b : cubeMul x y∈A <;> simp [p,a,b,sq]
    simp_rw [term]; rw [←sum_filter,sum_const,nsmul_eq_mul]
    have setEq : univ.filter (fun y => y∈A ∧ cubeMul x y∈A)=
        A.filter (fun y => cubeMul x y∈A) := by ext; simp
    rw [setEq]
  have punct f : (∀ S∈B,boolFourierCoeff n f S=boolFourierCoeff n f T) ↔
      ∀ x y,x≠z → y≠z → f x=f y := by
    have cz S : cubeChi n S z=1 := by simp [z,cubeChi]
    have orth x (hx : x≠z) : (∑ S∈B,cubeChi n S x)= -1 := by
      have h := sum_cubeChi_apply_mul_cubeChi_apply_eq_ite x z; simp_rw [cz,mul_one] at h
      rw [ite_eq_right hx,←sum_erase_add _ _ (mem_univ ∅)] at h
      change (∑ S∈B,cubeChi n S x)+cubeChi n ∅ x=0 at h
      rw [show cubeChi n ∅ x=1 by simp] at h; linarith only [h]
    constructor
    · intro eq; have atX x (hx : x≠z) : f x=boolFourierCoeff n f ∅-boolFourierCoeff n f T := by
        rw [←sum_boolFourierCoeff_mul_cubeChi f x,←sum_erase_add _ _ (mem_univ ∅)]
        change (∑ S∈B,_)+_= _
        rw [sum_congr rfl (fun S hs => congrArg (·*cubeChi n S x) (eq S hs)),←mul_sum,orth x hx]
        simp; ring
      exact fun x y hx hy => (atX x hx).trans (atX y hy).symm
    · intro eq; let v : BoolCube n := fun _ => false
      have nz : v≠z := fun h => by have e := congrFun h ⟨0,hn⟩; contradiction
      have rep x : f x=f v+(if x=z then f z-f v else 0) := by
        by_cases h : x=z
        · simp [h]
        · simp [h,eq x v h nz]
      have cf S (hs : S∈B) : boolFourierCoeff n f S=(f z-f v)/N := by
        conv_lhs => rw [funext rep]
        rw [boolFourierCoeff_add,boolFourierCoeff_const,ite_eq_right ((mem _).mp hs),zero_add,
          boolFourierCoeff_eq_sum_div_two_pow]; simp [ite_mul,cz,N]
      exact fun S hs => (cf S hs).trans (cf T hT).symm
  refine ⟨T,(mem _).mp hT,⟨⟨cubeChi n T,?_,?_,?_⟩,fun _ ⟨f,h,u,e⟩ => e ▸ upper f h u⟩,lower,?_⟩
  · rw [expect_eq_sum_div_two_pow,sum_cubeChi_eq_ite,ite_eq_right ((mem _).mp hT),zero_div]
  · simp only [sq,cubeChi_mul_self,Fintype.expect_const]
  · rw [spectral]; simp [boolFourierCoeff_cubeChi,ite_pow,mul_ite]
  · have eq := punct K; simp only [corr] at eq; rw [flat,eq]
    have kEq x y : K x=K y ↔ D x=D y := by
      rw [value,value,div_left_inj₀ N0.ne',
        mul_left_inj' (pow_ne_zero 2 (div_ne_zero N0.ne' mp.ne')),Nat.cast_inj]
    simp_rw [kEq]

end BooleanCube
