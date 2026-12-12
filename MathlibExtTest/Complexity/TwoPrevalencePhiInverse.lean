/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TwoPrevalencePhiInverse
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (g h : ℝ) (pg : g∈Set.Ioo (0:ℝ) 1) (ph : h∈Set.Ioo (0:ℝ) 1) :
    let R := fun p : ℝ => let m := (1-p)*g+p*h; p*(1-p)*(h-g)^2/(m*(1-m))
    R (1/2)=1/4 → R (1/4)=1/5 → (g=1/4 ∧ h=3/4) ∨ (g=3/4 ∧ h=1/4) := by
  intro R a b
  have v := two_prevalence_phi_inverse (1/4) (3/4) g h (1/2) (1/4)
    (by norm_num) (by norm_num) pg ph (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have z := v.mp ⟨(by norm_num : _=(1/4:ℝ)).trans a.symm,(by norm_num : _=(1/5:ℝ)).trans b.symm⟩
  rcases z with ⟨x,y⟩|⟨x,y⟩
  · exact Or.inl ⟨x.symm,y.symm⟩
  · right; constructor <;> linarith only [x,y]
