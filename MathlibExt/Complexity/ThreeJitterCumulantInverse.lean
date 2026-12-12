/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

/-- **Three different noise levels identify a common source variance and unknown noise kurtosis.**
A centered source and independent centered standardized noise have finite fourth moments.
In three experiments scale the same noise law by factors whose squared sizes $z_i$ are
unknown. The observed variance is $V_i=A+z_i$, where $A$ is source variance, and its
fourth cumulant is $K_i=B+cz_i^2$, where $B,c$ are source and standardized noise fourth
cumulants. If the three variances are increasing and $c\ne0$, their six readings uniquely
identify $A,B,c,z_0,z_1,z_2$. With only two variance levels there can be distinct fits.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.20, p. 37, asks for the variance of the square of a
degree-one Fourier function on the sign cube. Separation of a common signal variance and an
unknown non-Gaussian noise kurtosis under three noise scales is proved here. -/
theorem three_jitter_cumulant_inverse (A B c : ℝ) (z : Fin 3 → ℝ) (nc : c ≠ 0)
    (up : z 0 < z 1) (high : z 1 < z 2) :
    let V := fun a (u : Fin 3 → ℝ) i => a+u i
    let K := fun b k (u : Fin 3 → ℝ) i => b+k*(u i)^2
    let v := V A z; let k := K B c z
    let slope := fun i j => (k j-k i)/(v j-v i)
    let C := (slope 1 2-slope 0 1)/(v 2-v 0)
    let a := (v 0+v 1-slope 0 1/C)/2
    let b := k 0-C*(v 0-a)^2
    C=c ∧ a=A ∧ b=B ∧ (∀ i,v i-a=z i) ∧ (∀ a' b' c' u,
      (V a' u=v ∧ K b' c' u=k) ↔ a'=A ∧ b'=B ∧ c'=c ∧ u=z) ∧
      ∀ {I J : Type} [Fintype I] [Fintype J] (p X : I → ℝ) (q Y : J → ℝ),
        let M := fun n : ℕ => ∑ i,p i*(X i)^n; let N := fun n : ℕ => ∑ j,q j*(Y j)^n
        M 0=1 → N 0=1 → M 1=0 → N 1=0 → M 2=A → N 2=1 → M 4=B+3*A^2 → N 4=c+3 →
          ∀ i r,r^2=z i → let H := fun n : ℕ => ∑ x,∑ y,p x*q y*(X x+r*Y y)^n
          H 2=v i ∧ H 4-3*(H 2)^2=k i := by
  intro V K v k slope C a b
  have diff i j (ne : v j≠v i) : slope i j=c*(z j+z i) := by
    apply (div_eq_iff (sub_ne_zero.mpr ne)).mpr; dsimp only [k,K,v,V]; ring
  have v1 : v 0<v 1 := add_lt_add_right up _; have v2 : v 1<v 2 := add_lt_add_right high _
  have coeff : C=c := by
    apply (div_eq_iff (sub_ne_zero.mpr (v1.trans v2).ne')).mpr
    rw [diff _ _ v2.ne',diff _ _ v1.ne']; dsimp only [v,V]; ring
  have first : a=A := by
    dsimp only [a]; rw [coeff,diff _ _ v1.ne']; dsimp only [V,v]; field_simp [nc]; ring
  have second : b=B := by dsimp only [b,k,K]; rw [coeff,first]; dsimp only [v,V]; ring
  have inv i : v i-a=z i := by rw [first]; dsimp only [v,V]; ring
  refine ⟨coeff,first,second,inv,(fun a' b' c' u => ⟨?_,?_⟩),?_⟩
  · rintro ⟨vv,kk⟩; have mass i : a'+u i=v i := congrFun vv i
    have four i : b'+c'*(u i)^2=k i := congrFun kk i
    have sd i j (ne : v j≠v i) : slope i j=c'*(u j+u i) := by
      apply (div_eq_iff (sub_ne_zero.mpr ne)).mpr; rw [←four,←four,←mass,←mass]; ring
    have cc : C=c' := by
      apply (div_eq_iff (sub_ne_zero.mpr (v1.trans v2).ne')).mpr
      rw [sd _ _ v2.ne',sd _ _ v1.ne',←mass,←mass]; ring
    have cn : c'≠0 := (cc.symm.trans coeff) ▸ nc
    have aa : a=a' := by dsimp only [a]; rw [cc,sd _ _ v1.ne',←mass,←mass]; field_simp [cn]; ring
    have bb : b=b' := by dsimp only [b]; rw [cc,aa,←four,←mass]; ring
    exact ⟨aa.symm.trans first,bb.symm.trans second,cc.symm.trans coeff,funext fun i => by
      linarith only [mass i,inv i,aa]⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩; exact ⟨rfl,rfl⟩
  · intro I J _ _ p X q Y M N m0 n0 m1 n1 m2 n2 m4 n4 i r scale H
    let E := fun (f : I → J → ℝ) => ∑ x,p x*(∑ y,q y*f x y)
    let F := fun (h d : ℕ) x y => (X x)^h*(Y y)^d
    have prod h d : E (F h d)=M h*N d := by
      dsimp only [E,F,M,N]; simp_rw [mul_left_comm (q _) ((X _)^h),←mul_sum,←mul_assoc,←sum_mul]
    have lin (u : ℝ) (f : I → J → ℝ) : E (fun x y => u*f x y)=u*E f := by
      dsimp only [E]; simp_rw [mul_left_comm (q _) u,←mul_sum,mul_left_comm (p _) u,←mul_sum]
    have add (f g : I → J → ℝ) : E (fun x y => f x y+g x y)=E f+E g := by
      dsimp only [E]; simp only [mul_add,sum_add_distrib]
    have model h : H h=E (fun x y => (X x+r*Y y)^h) := by
      dsimp only [H,E]; simp_rw [mul_assoc,←mul_sum]
    have v2 : H 2=v i := by
      rw [model]; have ex : (fun x y => (X x+r*Y y)^2)=(fun x y =>
          F 2 0 x y+2*r*F 1 1 x y+r^2*F 0 2 x y) := by funext x y; dsimp only [F]; ring
      rw [ex]; simp only [add,lin,prod,m2,n0,m1,n1,m0,n2,scale,v,V]; ring
    refine ⟨v2,?_⟩; rw [v2,model]
    have ex : (fun x y => (X x+r*Y y)^4)=(fun x y => F 4 0 x y+4*r*F 3 1 x y+
        6*r^2*F 2 2 x y+4*r^3*F 1 3 x y+r^4*F 0 4 x y) := by funext x y; dsimp only [F]; ring
    rw [ex]; simp only [add,lin,prod,m4,n4,m0,n0,n1,m1,m2,n2,v,V,k,K,←scale]; ring

end MathlibExt.Probability
