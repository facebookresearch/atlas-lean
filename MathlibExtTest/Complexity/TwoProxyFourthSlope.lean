/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TwoProxyFourthSlope
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example {I J K : Type} [Fintype I] [Fintype J] [Fintype K] (p : I → ℝ) (q : J → ℝ) (r : K → ℝ)
    (s : I → ℝ) (u : J → ℝ) (v : K → ℝ) (b : ℝ) (nb : b≠0)
    (p1 : ∑ i, p i = 1) (q1 : ∑ i, q i = 1) (r1 : ∑ i, r i = 1)
    (s0 : ∑ i, p i * s i = 0) (u0 : ∑ i, q i * u i = 0) (v0 : ∑ i, r i * v i = 0)
    (nz : (∑ i,p i*(s i)^4)-3*(∑ i,p i*(s i)^2)^2≠0) :
    let M := fun (h k : ℕ) => ∑ i,∑ j,∑ l,p i*q j*r l*(s i+u j)^h*(b*s i+v l)^k
    M 2 0=2 → M 0 2=13 → M 1 1= -2 → M 3 1= -8 → M 2 2=26 →
      b= -2 ∧ (∑ i,p i*(s i)^2)=1 ∧ (∑ j,q j*(u j)^2)=1 ∧ (∑ l,r l*(v l)^2)=9 := by
  intro M xx yy xy t f
  obtain ⟨_,be,se,ue,ve⟩ := two_proxy_fourth_slope p q r s u v p1 q1 r1 s0 u0 v0 b nb nz
  change (M 2 2-M 2 0*M 0 2-2*(M 1 1)^2)/(M 3 1-3*M 2 0*M 1 1)=b at be
  change M 1 1/_=_ at se; change M 2 0-M 1 1/_=_ at ue; change M 0 2-_*M 1 1=_ at ve
  rw [be] at se ue ve; norm_num [xx,yy,xy,t,f] at be; rw [←be] at se ue ve ⊢
  norm_num [xx,yy,xy] at se ue ve; exact ⟨rfl,se.symm,ue.symm,ve.symm⟩
