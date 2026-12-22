/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.SystemsBiology.PTMSteadyStateElimination
import Mathlib.Tactic.NormNum

/-! # Positive-core reconstruction and failures at the boundary -/

open PTMElimination

private theorem eraseOne : ({0, 1} : Finset (Fin 2)).erase 1 = {0} := by decide

-- Core (2,1) gives s=(1,3), r=(1,2), P=3, and cut weights (3,2).
example : cutWeight (![1, 3] : Fin 2 → ℝ) ![1, 2] 0 = 3 ∧
    cutWeight (![1, 3] : Fin 2 → ℝ) ![1, 2] 1 = 2 := by
  norm_num [cutWeight, Finset.univ_fin2, eraseOne]

-- Unit concentrations are an interior steady state; the three matching fluxes balance.
example : reversibleNetwork.massActionField (fun _ => 1) ![1, 1, 1, 1, 1] = 0 := by
  apply (reversibleBalances 1 1 1 1 1).1.mpr
  norm_num [Balanced, threePairRates, Fin.forall_fin_succ, Fin.sum_univ_succ]

-- At core (2,2) and cut total four, the reconstruction forces Y=2.
example (a : Fin 2 → ℝ) (y : ℝ)
    (h : Balanced threePairRates threePairRates a ![2, 2] y)
    (ht : (∑ i, a i) + y = 4) (hn : ∀ i, 0 ≤ a i) (hy : 0 ≤ y) : y = 2 := by
  have hr (i j : Fin 2) : 0 ≤ threePairRates i j := by
    unfold threePairRates
    split <;> norm_num
  have hb (j : Fin 2) : 0 < (![2, 2] : Fin 2 → ℝ) j := by fin_cases j <;> norm_num
  have hp := positiveCoreParametrization threePairRates threePairRates hr hr
    positiveTotalsBoundaryCounterexample.2.2.1 a ![2, 2] hb y 4 ((∑ j, ![2, 2] j) + y)
    (by norm_num)
  have he := (hp.2.mp ⟨h, ht, rfl, hn, hy⟩).2.1
  norm_num [cutWeight, threePairRates, Finset.univ_fin2, eraseOne, Fin.sum_univ_two,
    Fin.prod_univ_two] at he
  exact he

-- On the face b₁=0 a previously nonzero symbolic forward cut edge vanishes.
example : reversibleNetwork.massActionField (fun _ => 1) ![1, 0, 1, 0, 0] 0 = 0 := by
  exact congrFun positiveTotalsBoundaryCounterexample.2.2.2.1 0

-- With positive core B=1, changing only the cut split preserves stationarity.
example (t : ℝ) : dissociationNetwork.massActionField (fun _ => 1) ![t, 1-t, 1, 0] = 0 :=
  (positiveCoreNoninjectivity.1 t (1-t) 1 0).2 rfl
