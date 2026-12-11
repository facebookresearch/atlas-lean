/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.UnanimitySuperadditive
import Mathlib.Tactic.NormNum

open Finset
open MathlibExt.GameTheory.ShapleyValue

/-! ### Osborne and Rubinstein's split of the market game -/

-- The market game of Example 294.3 is `u_{0,1} + u_{0,2} − u_N`. Its proof of Proposition 293.1
-- moves the negative term across: both `u_{0,1} + u_{0,2}` and `u_N` are superadditive.
example : IsSuperadditive (∑ T ∈ ({{0, 1}, {0, 2}} : Finset (Finset (Fin 3))),
    (1 : ℝ) • unanimity T) :=
  isSuperadditive_sum_smul_unanimity _ _ fun _ _ => zero_le_one

example : IsSuperadditive (unanimity (univ : Finset (Fin 3))) := isSuperadditive_unanimity _

-- With nonnegative coefficients the sum is cohesive, through superadditivity.
example : IsCohesive (∑ T ∈ ({{0, 1}, univ} : Finset (Finset (Fin 3))),
    (if T = univ then (2 : ℝ) else 1) • unanimity T) :=
  isCohesive_sum_smul_unanimity _ _ fun T _ => by split_ifs <;> norm_num

-- An instance of the inequality: `{0}` and `{1, 2}` are worth `0` each in `u_{0,1}`, the grand
-- coalition `1`.
example : (unanimity ({0, 1} : Finset (Fin 3))).charFun ↑({0} : Finset (Fin 3)) +
    (unanimity ({0, 1} : Finset (Fin 3))).charFun ↑({1, 2} : Finset (Fin 3)) ≤
      (unanimity ({0, 1} : Finset (Fin 3))).charFun ↑({0} ∪ {1, 2} : Finset (Fin 3)) :=
  isSuperadditive_unanimity _ _ _ (by decide)

/-! ### Boundary: a negative coefficient -/

-- `−u_{0,1}` on two players is not superadditive: `{0}` and `{1}` are worth `0` each and their
-- union `−1`. So the hypothesis `0 ≤ c T` cannot be dropped.
example : ¬ IsSuperadditive ((-1 : ℝ) • unanimity (univ : Finset (Fin 2))) := by
  intro h
  have := h {0} {1} (by decide)
  have hne : (univ : Finset (Fin 2)) ≠ ∅ := by decide
  have hu : ({0} ∪ {1} : Finset (Fin 2)) = univ := by decide
  simp only [charFun_smul, unanimity_charFun hne, hu, coe_univ, Set.Subset.rfl, ite_true] at this
  norm_num [Set.subset_def] at this
