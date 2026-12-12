/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TernaryJointContrastLeak
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let E := fun (u v : ℝ) => (2*(u^2-v^2)+2*u*v)^2+((u^2-v^2)+4*u*v)^2
    (∀ u v,u^2+v^2=1 → 1≤E u v) ∧ ∃ u v,u^2+v^2=1 ∧ E u v=1 := by
  intro E
  have z := ternary_joint_contrast_leak 2 1 1 2 (by norm_num)
  obtain ⟨lower,attain,_⟩ := z
  constructor
  · intro u v uv; have bound := lower u v uv
    norm_num [E] at bound ⊢; exact bound
  · obtain ⟨u,v,uv,h⟩ := attain; refine ⟨u,v,uv,?_⟩; convert h using 1 <;> norm_num [E]
