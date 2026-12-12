/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GeometricInspectionPeriod
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let cost := fun j : ℕ => ((j:ℝ)+1+2)*(∑' i : ℕ,((1/2:ℝ)^(j+1))^i)-1/(1-1/2)
    ∀ j,(∀ i,cost j≤cost i) ↔ j=1 := by
  intro cost; obtain ⟨_,_,_,m,before,_,opt⟩ := geometric_inspection_period (1/2) 2 (by constructor <;> norm_num)
  have a := before 0; have b := before 1; norm_num at a b
  have pos : 0<m := by simpa using a
  have eq : m=1 := by omega
  subst m; intro j; have z := opt j; norm_num [cost] at z ⊢; exact z
