/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.FacilityCostShapley
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

open Finset
open MathlibExt.GameTheory.ShapleyValue
open MathlibExt.GameTheory.ApproximateCore
open MathlibExt.GameTheory.BondarevaShapleyWanted
open MathlibExt.GameTheory.FacilityCostShapley

/-! ### The cost table and the Shapley cost shares -/

-- The Shapley shares recover the full cost `8 = c(abc)`.
example : ∑ i, shapleyFormula facilityCost i = facilityCost.charFun Set.univ := by
  rw [shapleyFormula_facilityCost, Fin.sum_univ_three, facilityCost_table.2.2.2.2.2.2]
  norm_num

-- `{b, c}` is the only rejecting pair: `{a, b}` pays `17/3 ≤ 6` and `{a, c}` pays `37/6 ≤ 7`.
example : ∑ i ∈ ({0, 1} : Finset (Fin 3)), shapleyFormula facilityCost i ≤
      facilityCost.charFun ↑({0, 1} : Finset (Fin 3)) ∧
    ∑ i ∈ ({0, 2} : Finset (Fin 3)), shapleyFormula facilityCost i ≤
      facilityCost.charFun ↑({0, 2} : Finset (Fin 3)) := by
  rw [shapleyFormula_facilityCost, facilityCost_table.2.2.2.1, facilityCost_table.2.2.2.2.2.1,
    sum_pair (by decide), sum_pair (by decide)]
  norm_num

-- Each agent's Shapley share is at most its standalone cost.
example : shapleyFormula facilityCost 0 ≤ facilityCost.charFun ↑({0} : Finset (Fin 3)) ∧
    shapleyFormula facilityCost 1 ≤ facilityCost.charFun ↑({1} : Finset (Fin 3)) ∧
    shapleyFormula facilityCost 2 ≤ facilityCost.charFun ↑({2} : Finset (Fin 3)) := by
  rw [shapleyFormula_facilityCost, facilityCost_table.1, facilityCost_table.2.1,
    facilityCost_table.2.2.1]
  norm_num

/-! ### The cost core -/

-- Mistake: the equal split is not a core allocation, since `{b, c}` would pay `16/3 > 4`.
example : ¬ IsGammaCore facilityCost 1 ![8 / 3, 8 / 3, 8 / 3] := by
  intro h
  have := h.noOvercharge {1, 2}
  rw [facilityCost_charFun_bc, sum_pair (by decide)] at this
  norm_num at this

-- In worth orientation, `-α` is a core allocation of `-c` for each cost-core allocation `α`, so
-- by the Bondareva–Shapley theorem the negated cost game is balanced.
example : IsBalanced (-facilityCost) :=
  (bondareva_shapley _).1
    ⟨_, (isGammaCore_one_iff_isCoreAllocation facilityCost _).1 isGammaCore_facilityCost_abc⟩
