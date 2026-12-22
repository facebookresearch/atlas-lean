/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.ExponentSystemElimination

open GroupKnapsack

-- The inverse prefix precedes the inverse suffix even in a noncommutative group.
example {G : Type*} [Group G] (a b g : G) (n : ℕ) :
    (([.const a, .pow g true, .const b] : List (ExponentFactor G Bool)).map
      (ExponentFactor.eval (fun _ => n))).prod = 1 ↔ g ^ n = a⁻¹ * b⁻¹ := by
  simpa [ExponentFactor.eval] using
    exponentPivotWord_iff (fun _ : Bool => n) true g [.const a] [.const b]

-- The remaining equation keeps its witness for `false` while `true` is solved separately.
example {G : Type*} [Group G] (a b g : G) :
    ExponentSystemSolvable
      ([[.const a, .pow (a⁻¹ * b⁻¹) true, .const b], [.pow g false, .const g⁻¹]] :
        List (List (ExponentFactor G Bool))) := by
  apply (exponentSystemSolvable_cons_pivot_iff true (a⁻¹ * b⁻¹) [.const a] [.const b]
    [[.pow g false, .const g⁻¹]] (by simp [ExponentWordAvoids])
      (by simp [ExponentWordAvoids]) (by simp [ExponentWordAvoids])).mpr
  refine ⟨fun _ => 1, ?_, 1, ?_⟩
  · intro e he
    obtain rfl := List.mem_singleton.mp he
    simp [ExponentFactor.eval]
  · simp [ExponentFactor.eval]

-- Freshness alone is not enough to drop an equation: the required power may not exist.
example {G : Type*} [Group G] (g : G) (hg : g ≠ 1) :
    ¬ ExponentSystemSolvable
      ([[.pow 1 true, .const g]] : List (List (ExponentFactor G Bool))) := by
  intro h
  obtain ⟨_, _, n, hn⟩ := (exponentSystemSolvable_cons_pivot_iff true (1 : G) [] [.const g]
    [] (by simp [ExponentWordAvoids]) (by simp [ExponentWordAvoids]) (by simp)).mp h
  apply hg
  simpa [ExponentFactor.eval, inv_eq_one] using hn.symm
