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

/-- **The first-order variance of a pairwise band-energy estimate has unique additive controls.**
Let $f$ be a real function on the Boolean cube and $B$ a set of labels; write
$P=\sum_{S\in B}\hat f(S)\chi_S$ for the band projection, $E=\sum_{S\in B}\hat f(S)^2$ for the
band energy and $K(x,y)=f(x)f(y)\sum_{S\in B}\chi_S(x)\chi_S(y)$. Means are over independent
uniform inputs $x,y$. Then the mean of $K$ is $E$; the centered product $a(x)=f(x)P(x)-E$ has
mean zero; and the residual $R(x,y)=K(x,y)-E-a(x)-a(y)$ has mean zero in each argument with the
other fixed. For all real functions $u,v$ on the cube with mean zero, the mean of
$(K(x,y)-E-u(x)-v(y))^2$ equals its value at $u=v=a$ plus the mean of $(u-a)^2$ plus the mean
of $(v-a)^2$, so the two are equal exactly when $u=a$ and $v=a$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 3.41(a), p. 90, asks about estimating Fourier coefficients with
a shared sample batch. For the unbiased two-independent-input estimate of a band energy, the
optimal additive one-input control functions, the residual variance and its equality
characterization among centered additive corrections are proved here; this is a quadratic
estimate rather than the coefficient estimates in the exercise. -/
theorem walsh_pair_energy_control {n : ℕ} (f : BoolCube n → ℝ) (B : Finset (Finset (Fin n))) :
    let P := fun x => ∑ S∈B,boolFourierCoeff n f S*cubeChi n S x
    let E := ∑ S∈B,boolFourierCoeff n f S^2
    let K := fun x y => f x*f y*(∑ S∈B,cubeChi n S x*cubeChi n S y)
    let a := fun x => f x*P x-E
    let R := fun x y => K x y-E-a x-a y
    let V := fun (u v : BoolCube n → ℝ) => 𝔼 x,𝔼 y,(K x y-E-u x-v y)^2
    (𝔼 x,𝔼 y,K x y)=E ∧ (𝔼 x,a x)=0 ∧ (∀ x,(𝔼 y,R x y)=0 ∧ (𝔼 y,R y x)=0) ∧
      ∀ u v,(𝔼 x,u x)=0 → (𝔼 y,v y)=0 → V u v=V a a+(𝔼 x,(u x-a x)^2)+(𝔼 y,(v y-a y)^2) ∧
        (V u v=V a a ↔ u=a ∧ v=a) := by
  classical
  intro P E K a R V
  have row x : (𝔼 y,K x y)=f x*P x := by
    dsimp only [K,P]; simp_rw [mul_sum,expect_sum_comm]; apply sum_congr rfl; intro S _
    have e y : f x*f y*(cubeChi n S x*cubeChi n S y)=(f x*cubeChi n S x)*(f y*cubeChi n S y) := by
      ring
    simp_rw [e,←mul_expect,←boolFourierCoeff_eq_expect]; ring
  have col x : (𝔼 y,K y x)=f x*P x := by
    have e y : K y x=K x y := by
      dsimp [K]; rw [mul_comm (f y)]; congr 1; exact sum_congr rfl fun _ _ => mul_comm ..
    simp_rw [e,row]
  have proj : (𝔼 x,f x*P x)=E := by
    dsimp only [P,E]; simp_rw [mul_sum,expect_sum_comm]; apply sum_congr rfl; intro S _
    have e x : f x*(boolFourierCoeff n f S*cubeChi n S x)=
        boolFourierCoeff n f S*(f x*cubeChi n S x) := by
      ring
    simp_rw [e,←mul_expect,←boolFourierCoeff_eq_expect,sq]
  have center : (𝔼 x,a x)=0 := by
    dsimp only [a]; rw [expect_sub_distrib,Fintype.expect_const,proj,sub_self]
  have residual x : (𝔼 y,R x y)=0 ∧ (𝔼 y,R y x)=0 := by
    dsimp only [R]; simp_rw [expect_sub_distrib,Fintype.expect_const,center,row,col]
    dsimp only [a]; constructor <;> ring
  refine ⟨by simp_rw [row,proj],center,residual,?_⟩; intro u v hu hv
  let b := fun x => a x-u x; let c := fun y => a y-v y
  have cb : (𝔼 y,c y)=0 := by dsimp only [c]; rw [expect_sub_distrib,center,hv,sub_self]
  have cross : (𝔼 x,𝔼 y,R x y*c y)=0 := by
    rw [expect_comm]; simp_rw [←expect_mul,(residual _).2,zero_mul,Fintype.expect_const]
  have gap : V u v=V a a+(𝔼 x,(u x-a x)^2)+(𝔼 y,(v y-a y)^2) := by
    have e x y : (K x y-E-u x-v y)^2=R x y^2+(u x-a x)^2+(v y-a y)^2+
        2*(b x*R x y)+2*(R x y*c y)+2*(b x*c y) := by dsimp only [b,c,R]; ring
    dsimp only [V]
    simp_rw [e,expect_add_distrib,Fintype.expect_const,←mul_expect,(residual _).1,cb,mul_zero,cross]
    simp only [Fintype.expect_const]; dsimp only [R]; ring
  refine ⟨gap,⟨?_,fun eq => by rw [eq.1,eq.2]⟩⟩; intro hit
  have pos (h : BoolCube n → ℝ) : 0≤𝔼 x,(h x-a x)^2 := expect_nonneg fun _ _ => sq_nonneg _
  have zero (h : BoolCube n → ℝ) (z : (𝔼 x,(h x-a x)^2)=0) : h=a := by
    funext x
    have eq := (expect_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp z x (mem_univ _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp eq)
  exact ⟨zero u (by linarith only [gap,hit,pos u,pos v]),
    zero v (by linarith only [gap,hit,pos u,pos v])⟩

end BooleanCube
