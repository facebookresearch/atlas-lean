/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ExactBalancedTribesRepair
import Mathlib.Tactic

open BooleanCube Finset
open scoped BigOperators

example : ∃ g : (Fin 2 → BoolCube 2) → Bool,
    (𝔼 x,if g x then (1:ℝ) else 0)=1/2 ∧
    (𝔼 x,if (decide (∃ i,x i=fun _ => true))≠g x then (1:ℝ) else 0)=1/16 := by
  obtain ⟨g,_,fair,edit,_⟩ := exact_balanced_tribes_repair 1 1 (by norm_num) (by norm_num)
  exact ⟨g,fair,by convert edit using 1; norm_num⟩
