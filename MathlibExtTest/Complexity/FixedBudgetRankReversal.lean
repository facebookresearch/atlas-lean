/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FixedBudgetRankReversal
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let a : Fin 4 → ℝ := ![3,2,1,0]; let b : Fin 4 → ℝ := ![0,1,2,3]
    let P : Finset (Fin 4) := {0,1}; let D : Finset (Fin 4) := {0}; let U : Finset (Fin 4) := {3}
    let cmp := fun (f : Fin 4 → ℝ) i j => if f j<f i then (1:ℝ) else if f i<f j then 0 else 1/2
    let A := fun Q : Finset (Fin 4) => ∑ i∈Q,∑ j∈univ\Q,(cmp a i j-cmp b i j)
    ∀ d⊆P,∀ u⊆univ\P,d.card=1 → u.card=1 → A ((P\D)∪U)≤A ((P\d)∪u) := by
  intro a b P D U cmp A
  have opt := (fixed_budget_rank_reversal a b P D U (by decide) (by decide) (by decide)).2.mpr
    (by constructor <;> intro i hi j hj ne <;> fin_cases i <;> fin_cases j <;>
          norm_num [P,U,D,a,b,Fin.sum_univ_succ] at *)
  intro d dp u up dc uc; exact opt d dp u up (by simpa [D] using dc) (by simpa [U] using uc)
