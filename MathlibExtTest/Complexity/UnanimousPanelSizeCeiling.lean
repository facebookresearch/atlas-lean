/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.UnanimousPanelSizeCeiling
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- For raw improvements 4/45 and 8/153, the odds of any size-two fit are
-- forced to 1/2 and the gain to one. Hence two really is the last feasible
-- size, not just a numerical guess at a cutoff. Its ceiling is attained by
-- genuine unanimity probabilities (success probability 2/3).
example :
    let A := fun n (x : ℝ) => 1/(1+x^n)
    let D := fun n x => A (n+1) x-A n x
    let fits := fun n d => ∃ x∈Set.Ioo (0:ℝ) 1,∃ g∈Set.Ioc (0:ℝ) 1,
      g*D n x=d ∧ g*D (n+1) x=(10/17)*d
    ∀ n : ℕ,fits n (4/45) ↔ n≤2 := by
  intro A D fits
  obtain ⟨C,anti,live,rule,_,_⟩ := unanimous_panel_size_ceiling (10/17) (by constructor <;> norm_num)
  change ∀ n d,fits n d ↔ 0<d ∧ d≤C n at rule
  have low : 4/45≤C 2 := ((rule 2 (4/45)).mp (by
    refine ⟨1/2,by constructor <;> norm_num,1,by constructor <;> norm_num,?_,?_⟩ <;>
      norm_num [D,A])).2
  obtain ⟨x,hx,g,hg,one,two⟩ := (rule 2 (C 2)).mpr ⟨live 2,le_rfl⟩
  have eq : D 3 x=(10/17)*D 2 x := by apply mul_left_cancel₀ hg.1.ne'; linear_combination two-(10/17)*one
  have pos n : 0<1+x^n := add_pos zero_lt_one (pow_pos hx.1 n)
  have relation : (2*x-1)*(-5*x^3+6*x^2+3*x+10)=0 := by
    dsimp [D,A] at eq; field_simp [(pos 2).ne',(pos 3).ne',(pos 4).ne'] at eq
    have z : (x^2*(1-x))*((2*x-1)*(-5*x^3+6*x^2+3*x+10))=0 := by linear_combination eq
    exact (mul_eq_zero.mp z).resolve_left (mul_pos (sq_pos_of_pos hx.1) (sub_pos.mpr hx.2)).ne'
  have p : 0< -5*x^3+6*x^2+3*x+10 := by
    nlinarith only [hx.1,sq_nonneg x,mul_pos (sq_pos_of_pos hx.1) (sub_pos.mpr hx.2)]
  have r := (mul_eq_zero.mp relation).resolve_right p.ne'; have xv : x=1/2 := by linarith only [r]
  rw [xv] at one; norm_num [D,A] at one
  have exactC : C 2=4/45 := by linarith only [one,hg.2,low]
  intro n; rw [rule,←exactC,anti.le_iff_ge]; exact and_iff_right (live 2)
