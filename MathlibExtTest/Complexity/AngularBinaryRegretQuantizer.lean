/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.AngularBinaryRegretQuantizer
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (c : ℝ) (hc : c∈Set.Icc (1/2:ℝ) 2) (A B : ℝ) :
    ((∀ x∈Set.Icc (1/2:ℝ) c,|A/x-(1-A)*x|≤1/3) ∧
      ∀ x∈Set.Icc c (2:ℝ),|B/x-(1-B)*x|≤1/3) ↔ c=1 ∧ A=1/3 ∧ B=2/3 := by
  have h := angular_binary_regret_quantizer (1/2) 2 (by norm_num) (by norm_num)
  convert h.2.2.1 c hc A B using 2 <;> norm_num

example (x q : ℝ) (p : 0 < x) :
    let t := x^2/(1+x^2); let risk := fun y : ℝ => t*(1-y)^2+(1-t)*y^2
    (risk q-risk t)/(t*(1-t))=|q/x-(1-q)*x|^2 := by
  intro t risk; rw [sq_abs]; dsimp only [risk,t]; field_simp [p.ne']; ring
