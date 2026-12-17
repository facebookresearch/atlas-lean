/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.FieldTheory.RadicalTower
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for finite towers of radical adjunctions

* For every tower, the fields form a chain, and each step is the field generated over the
  previous field by the adjoined element, viewed over the base field.
* The field $\mathbb{Q}(\sqrt{2})$ inside $\mathbb{R}$ is the top of a one-step tower over
  $\mathbb{Q}$, adjoining $\sqrt{2}$ with exponent $2$.
-/

@[expose] public section

namespace IntermediateField.RadicalTowerTests

open IntermediateField

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

-- The fields of a tower form a chain.
example (T : RadicalTower F E) (j : Fin T.m) : T.K j.castSucc ≤ T.K j.succ := by
  rw [T.K_succ j]
  exact fun x hx => subset_adjoin F _ (Set.mem_insert_of_mem _ hx)

-- Each step is the field generated over the previous field by the adjoined element.
example (T : RadicalTower F E) (j : Fin T.m) :
    T.K j.succ = (adjoin (T.K j.castSucc) {T.u j}).restrictScalars F := by
  rw [restrictScalars_adjoin, T.K_succ j, Set.union_singleton]

/-- The one-step tower `ℚ ⊆ ℚ(√2)` inside `ℝ`, adjoining `√2` with exponent `2`. -/
noncomputable def sqrtTwoTower : RadicalTower ℚ ℝ where
  m := 1
  K := ![⊥, adjoin ℚ {Real.sqrt 2}]
  u := fun _ => Real.sqrt 2
  n := fun _ => 2
  K_zero := rfl
  u_mem := fun j => by
    fin_cases j
    exact mem_adjoin_simple_self ℚ (Real.sqrt 2)
  n_pos := fun _ => two_pos
  K_succ := fun j => by
    fin_cases j
    change adjoin ℚ {Real.sqrt 2} = adjoin ℚ (insert (Real.sqrt 2) ((⊥ : IntermediateField ℚ ℝ) :
      Set ℝ))
    rw [← adjoin_empty ℚ ℝ, adjoin_insert_adjoin, insert_empty_eq]
  pow_mem := fun j => by
    fin_cases j
    change Real.sqrt 2 ^ 2 ∈ (⊥ : IntermediateField ℚ ℝ)
    rw [Real.sq_sqrt (by norm_num)]
    exact mem_bot.2 ⟨2, by norm_num⟩

-- The tower `ℚ ⊆ ℚ(√2)` has one step, and its top field is `ℚ(√2)`.
example : sqrtTwoTower.m = 1 ∧ sqrtTwoTower.K (Fin.last 1) = adjoin ℚ {Real.sqrt 2} :=
  ⟨rfl, rfl⟩

end IntermediateField.RadicalTowerTests
