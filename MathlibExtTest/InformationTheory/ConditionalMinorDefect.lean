/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ConditionalMinorDefect
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open InformationTheory Finset

-- For a two-by-two slice the upper estimate applies even without knowing
-- the total slice mass. The numerical example also detects failure exactly.
example (T : Bool → Bool → ℝ) (nn : ∀ i j, 0 ≤ T i j)
    (h : ∀ i j, |(∑ a, ∑ b, T a b)*T i j - (∑ b,T i b)*(∑ a,T a j)| ≤ 1/100) :
    |T false false*T true true - T false true*T true false| ≤ 1/25 := by
  have e := (conditional_minor_defect T nn).2.2.1 (1/100) (by norm_num) h false false true true
  convert e using 1; norm_num

example : let T := fun i j : Bool => if i=j then (3/8:ℝ) else 1/8
    ¬ (∀ i j, (∑ a, ∑ b, T a b)*T i j = (∑ b, T i b)*(∑ a, T a j)) := by
  intro T h
  have d := (conditional_minor_defect T (by
    intro i j; dsimp only [T]; split_ifs <;> norm_num)).2.2.2
  have zero := d.mp (fun i j => sub_eq_zero.mpr (h i j)) false false true true
  norm_num [T] at zero
