/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BiasedBorderInventory
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let A : Finset (ℕ × ℕ) := {(2,2),(1,0)}; let B : Finset (ℕ × ℕ) := {(2,2),(0,1)}
    let T := fun (s : Finset (ℕ × ℕ)) (p : ℝ) => ∑ v∈s,1/(p^v.1*(1-p)^v.2)
    T A (1/2)=T B (1/2) ∧ ¬∀ p∈Set.Ioo (0:ℝ) 1,T A p=T B p := by
  intro A B T
  have ca : ∀ i∈A,∀ j∈A,i ≤ j ∨ j ≤ i := by decide
  have cb : ∀ i∈B,∀ j∈B,i ≤ j ∨ j ≤ i := by decide
  refine ⟨by norm_num [A,B,T],fun eq => ?_⟩
  have same := (biased_border_inventory A B ca cb).mp eq
  have hi : (1,0)∈A := by decide
  rw [same] at hi; norm_num [B] at hi
