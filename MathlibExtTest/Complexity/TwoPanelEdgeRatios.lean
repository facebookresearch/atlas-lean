/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TwoPanelEdgeRatios
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (N : ℕ) (pn : 0<N) (a b : ℝ) (pa : 0<a) (pb : 0<b) :
    let E := fun (a b : ℝ) (n : ℕ) => Nat.rec (motive := fun _ => ℝ × ℝ) (0,0)
      (fun _ z => (z.1+(a+b),z.2+z.1*(a+b)+a*b)) n
    (E a b N).1=15/2 → (E (1/a) (1/b) N).1=15/2 → (E a b N).2=87/4 →
      N=3 ∧ ((a=1/2 ∧ b=2) ∨ (a=2 ∧ b=1/2)) := by
  intro E l r t
  apply (two_panel_edge_ratios N 3 pn (by decide) a b (1/2) 2 pa pb (by norm_num) (by norm_num)).2.mp
  change ((E a b N).1,(E (1/a) (1/b) N).1,(E a b N).2)=_
  have three x y : E x y 3=(3*(x+y),3*(x+y)^2+3*x*y) := by
    let S := x+y; let P := x*y
    change (((0+S)+S)+S,((0+0*S+P)+(0+S)*S+P)+((0+S)+S)*S+P)=(3*S,3*S^2+3*x*y)
    dsimp only [P]; congr 1 <;> ring
  change ((E a b N).1,(E (1/a) (1/b) N).1,(E a b N).2)=
    ((E (1/2) 2 3).1,(E (1/(1/2)) (1/2) 3).1,(E (1/2) 2 3).2)
  rw [l,r,t,three,three]; norm_num
