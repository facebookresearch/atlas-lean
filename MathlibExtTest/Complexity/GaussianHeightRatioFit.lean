/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GaussianHeightRatioFit
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (X Y : ℝ) (pX : X∈Set.Ioo (0:ℝ) 1) (pY : 1<Y)
    (one : X*(Y+1/Y)/2=5/8) (two : X^4*(Y^2+(1/Y)^2)/2=17/128) : X=1/2 ∧ Y=2 := by
  have h := (gaussian_height_ratio_fit (5/8) (17/128)).2
  have a := h X Y ⟨pX,pY,by simpa using one,two⟩
  have b := h (1/2) 2 ⟨by norm_num,by norm_num,by norm_num,by norm_num⟩
  exact ⟨a.1.trans b.1.symm,a.2.trans b.2.symm⟩

example : ¬ ∃ x y : ℝ,x∈Set.Ioo (0:ℝ) 1 ∧ 1<y ∧ x*(y+1/y)/2=1 ∧
    x^4*(y^2+(1/y)^2)/2=2 := by
  rintro ⟨x,y,p,q,a,b⟩
  have bad := (gaussian_height_ratio_fit 1 2).1.mp ⟨x,y,p,q,by simpa using a,b⟩
  norm_num at bad

-- The reported grid ratios really are the ratios of the two summed Gaussian kernels.
open Real in
example (a b : ℝ) (n : ℕ) :
    let g := fun t : ℝ => exp (-a*(t-b)^2)+exp (-a*(t+b)^2)
    g n/g 0=(exp (-a))^(n*n)*((exp (2*a*b))^n+(1/exp (2*a*b))^n)/2 := by
  intro g; let c := exp (-a*b^2)
  have zero : g 0=c+c := by simp [g,c]
  have ratio := (exp_nat_mul (-a) (n*n)).symm
  have hi := (exp_nat_mul (2*a*b) n).symm
  have lo : (1/exp (2*a*b))^n=exp ((n:ℝ)*(-(2*a*b))) := by
    rw [one_div,←exp_neg,←exp_nat_mul]
  have f (x : ℝ) : g x=c*(exp (-a*x^2)*(exp (x*(2*a*b))+exp (x*(-(2*a*b))))) := by
    dsimp only [c,g]; rw [mul_add,mul_add,←exp_add,←exp_add,←exp_add,←exp_add]
    congr 2 <;> ring
  rw [zero,f,ratio,hi,lo,Nat.cast_mul,show (n:ℝ)*n*(-a)= -a*(n:ℝ)^2 by ring]
  have pc : 0<c := exp_pos _; field_simp [pc.ne',(add_pos pc pc).ne']; ring
