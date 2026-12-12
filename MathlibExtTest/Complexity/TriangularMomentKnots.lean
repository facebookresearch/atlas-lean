/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TriangularMomentKnots
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

open MeasureTheory

example (l v r : ℝ) (lv : l<v) (vr : v<r) :
    let M := fun (l h r : ℝ) (n : ℕ) => 2/(r-l)*
      ((∫ x in l..h,x^n*(x-l))/(h-l)+(∫ x in h..r,x^n*(r-x))/(r-h))
    M l v r 1=1/3 → M l v r 2=1/2 → M l v r 3=1/2 → l= -1 ∧ v=0 ∧ r=2 := by
  intro M one two three
  have h := triangular_moment_knots (-1) 0 2 (by norm_num) (by norm_num)
  have eq1 := h.1; change 3*M (-1) 0 2 1= -1+0+2 at eq1
  have eq2 := h.2.1; change (3*M (-1) 0 2 1)^2-6*M (-1) 0 2 2= -1*0+0*2+ -1*2 at eq2
  have eq3 := h.2.2.1
  change 10*M (-1) 0 2 3-(3*M (-1) 0 2 1)^3+
    2*(3*M (-1) 0 2 1)*((3*M (-1) 0 2 1)^2-6*M (-1) 0 2 2)= -1*0*2 at eq3
  have u : M (-1) 0 2 1=1/3 := by linarith only [eq1]
  rw [u] at eq2 eq3; have q : M (-1) 0 2 2=1/2 := by linarith only [eq2]
  rw [q] at eq3; have r3 : M (-1) 0 2 3=1/2 := by linarith only [eq3]
  apply (h.2.2.2 l v r lv vr).mp
  exact ⟨one.trans u.symm,two.trans q.symm,three.trans r3.symm⟩
