/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CrossPanelPairDesign
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

example {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    [DecidableEq I] [DecidableEq J] {Ω Ψ : Type} [Fintype Ω] [Fintype Ψ]
    (P : Ω → ℝ) (Q : Ψ → ℝ) (p₀ : ∀ x,0≤P x) (q₀ : ∀ y,0≤Q y)
    (p₁ : ∑ x,P x=1) (q₁ : ∑ y,Q y=1) (X : I → Ω → ℝ) (Y : J → Ψ → ℝ)
    (mx : ∀ i,(∑ x,P x*X i x)=1) (my : ∀ j,(∑ y,Q y*Y j y)=1)
    (xx : ∀ i j,(∑ x,P x*(X i x*X j x))=1^2+(if i=j then 1 else 0))
    (yy : ∀ i j,(∑ y,Q y*(Y i y*Y j y))=1^2+(if i=j then 1 else 0)) (e : I × J) :
    (∑ x,P x*(∑ y,Q y*(X e.1 x*Y e.2 y-1)^2))=3 := by
  let s : Finset (I × J) := {e}
  have h := (cross_panel_pair_design P Q p₀ q₀ p₁ q₁ X Y 1 1 1 1 one_ne_zero one_ne_zero
    zero_lt_one zero_lt_one mx my xx yy s (singleton_nonempty _)).2.1 s (singleton_nonempty _)
  have row (i : I) : ((s.filter (fun p => p.1=i)).card:ℝ)^2=if e.1=i then 1 else 0 := by
    by_cases q : e.1=i <;> simp [s,filter_singleton,q]
  have col (j : J) : ((s.filter (fun p => p.2=j)).card:ℝ)^2=if e.2=j then 1 else 0 := by
    by_cases q : e.2=j <;> simp [s,filter_singleton,q]
  simp only [row,col] at h
  simp [s] at h; linarith only [h]
