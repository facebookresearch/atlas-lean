/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Probability
open Finset
open scoped BigOperators

private theorem iidDiff {X : Type*} [Fintype X] [Nonempty X] (g : X → ℝ) (h : (𝔼 t, g t) = 0) :
      (𝔼 t,𝔼 s,(g t-g s)^2)=2*(𝔼 t,g t^2) := by
    have e t s : (g t-g s)^2=g t^2+g s^2-(2*g t)*g s := by ring
    simp only [e,expect_sub_distrib,expect_add_distrib,←mul_expect,Fintype.expect_const,
      h,mul_zero,sub_zero]; ring

/-- **The four-corner contrast measures the irreducible squared error of additive fitting.**
On two nonempty finite uniform factors, let $A$ be the row mean plus the column mean minus
the grand mean. For independent uniform $x,x',y,y'$, subtract the two row differences
across the chosen columns. Its mean square is four times the mean squared residual of $A$.
Fitting any additive score costs that residual plus its mean squared distance to $A$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.18, p. 237, asks for orthogonal component inner products and
related formulas in a product law. The random four-corner contrast formula, minimum additive
mean-square error and exact excess for two finite uniform factors are proved here. -/
theorem random_rectangle_additive_risk {I J : Type*} [Fintype I] [Fintype J] [Nonempty I]
    [Nonempty J] (f : I → J → ℝ) :
    let a := fun x => 𝔼 y,f x y
    let b := fun y => 𝔼 x,f x y
    let m := 𝔼 x,a x
    let A := fun x y => a x+b y-m
    let err := fun g : I → J → ℝ => 𝔼 x,𝔼 y,(f x y-g x y)^2
    let C := 𝔼 x,𝔼 x',𝔼 y,𝔼 y',(f x y-f x' y-f x y'+f x' y')^2
    C=4*err A ∧ (∀ (u : I → ℝ) (v : J → ℝ), err (fun x y => u x+v y)=
      err A+(𝔼 x,𝔼 y,(A x y-(u x+v y))^2)) ∧
      IsLeast {z | ∃ (u : I → ℝ) (v : J → ℝ), err (fun x y => u x+v y)=z} (err A) := by
  classical
  intro a b m A err C
  let R := fun x y => f x y-A x y
  have mb : (𝔼 y,b y)=m := by dsimp [b,m,a]; rw [expect_comm]
  have row x : (𝔼 y,R x y)=0 := by
    dsimp only [R,A]; simp_rw [expect_sub_distrib,expect_add_distrib,Fintype.expect_const,mb]
    change a x-(a x+m-m)=0; ring
  have col y : (𝔼 x,R x y)=0 := by
    dsimp only [R,A]; simp_rw [expect_sub_distrib,expect_add_distrib,Fintype.expect_const]
    change b y-(m+b y-m)=0; ring
  have risk (u : I → ℝ) (v : J → ℝ) : err (fun x y => u x+v y)=
      err A+(𝔼 x,𝔼 y,(A x y-(u x+v y))^2) := by
    let U := fun x => a x-u x-m; let V := fun y => b y-v y
    have cross : (𝔼 x,𝔼 y,V y*R x y)=0 := by
      rw [expect_comm]; simp_rw [←mul_expect,col,mul_zero]; simp
    have e x y : (f x y-(u x+v y))^2=(f x y-A x y)^2+(A x y-(u x+v y))^2+
        2*(U x*R x y+V y*R x y) := by dsimp [R,U,V,A]; ring
    dsimp only [err]
    simp only [e,expect_add_distrib,←mul_expect,row,mul_zero,zero_add,add_zero,cross]
  refine ⟨?_,risk,⟨⟨a,fun y => b y-m,?_⟩,?_⟩⟩
  · have e x x' y y' : f x y-f x' y-f x y'+f x' y'=(R x y-R x' y)-(R x y'-R x' y') := by
      dsimp [R,A]; ring
    have inner (x x' : I) := iidDiff (fun y : J => R x y-R x' y)
      (by rw [expect_sub_distrib,row,row,sub_self])
    dsimp only [C]; simp_rw [e,inner,←mul_expect]; rw [congrArg (2 * ·) (show
      (𝔼 x,𝔼 x',𝔼 y,(R x y-R x' y)^2)=(𝔼 y,𝔼 x,𝔼 x',(R x y-R x' y)^2) by
      conv_lhs => enter [2,x]; rw [expect_comm]
      rw [expect_comm])]
    simp_rw [iidDiff _ (col _),←mul_expect]; rw [expect_comm]; change 2*(2*err A)=_; ring
  · congr 1; funext x y; dsimp [A]; ring
  · rintro z ⟨u,v,rfl⟩; rw [risk]; exact le_add_of_nonneg_right
      (expect_nonneg fun x _ => expect_nonneg fun y _ => sq_nonneg _)

end MathlibExt.Probability
