/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.HawkDovePayoffs
import Mathlib.Tactic

open Convexity MathlibExt.GameTheory LemkeHowsonWanted TwoByTwo HawkDovePayoffs
open CorrelatedEquilibrium (IsCorrelatedEq)

namespace MathlibExtTest.GameTheory.HawkDovePayoffs

local notation "cost" => fun (i : Fin 2) (s : Fin 2 → Fin 2) => -table (s i) (s (1 - i))

-- The interior independent equilibrium actually gives two thirds to both; equality of mixed
-- action probabilities alone would not check the payoff convention or the order of the actions.
example : let x : StdSimplex ℝ (Fin 2) := firstProbEquiv.symm ⟨2 / 3, by constructor <;> norm_num⟩
    IsBimatrixNash table (Function.swap table) x x ∧ bilinPayoff table x x = 2 / 3 := by
  intro x
  have hx : x.weights 0 = 2 / 3 := by simp [x]
  have hy : x.weights 1 = 1 / 3 := by linarith [x.total_fin_two]
  exact ⟨(nash_iff x x).mpr (Or.inr (Or.inr ⟨hx, hx⟩)), by
    norm_num [bilinPayoff, Fin.sum_univ_two, table, hx, hy]⟩

-- At disparity one, a total of three halves is too low; the sharp lower endpoint is attainable.
example : (∃ μ, IsCorrelatedEq cost μ 0 ∧ earn μ 0 + earn μ 1 = 23 / 15 ∧
    earn μ 0 - earn μ 1 = 1) ∧ ¬ ∃ μ, IsCorrelatedEq cost μ 0 ∧
    earn μ 0 + earn μ 1 = 3 / 2 ∧ earn μ 0 - earn μ 1 = 1 := by
  rw [welfare_at_gap, welfare_at_gap]; norm_num

-- A positive HH probability is necessary at the minimum, not an artifact of the construction.
example : ∃ μ, IsCorrelatedEq cost μ 0 ∧ earn μ 0 = 2 / 5 ∧ earn μ 1 = 2 / 5 ∧
    μ ![1, 1] = 1 / 5 := by
  obtain ⟨μ, he, hu, hv⟩ := (payoff_region (2 / 5) (2 / 5)).mpr (by norm_num)
  have h := ((extremizers μ he).2.mp (by rw [hu, hv]; norm_num)).2.2.2
  exact ⟨μ, he, hu, hv, h⟩

-- The pure payoff pair from DD lies inside the obedient payoff triangle, but a mediator cannot
-- realize it by recommending DD for certain. Payoff feasibility differs from law feasibility.
example : (∃ μ, IsCorrelatedEq cost μ 0 ∧ earn μ 0 = 1 ∧ earn μ 1 = 1) ∧
    ¬ IsCorrelatedEq cost (fun s => if s 0 = 0 ∧ s 1 = 0 then 1 else 0) 0 := by
  refine ⟨(payoff_region 1 1).mpr (by norm_num), fun h => ?_⟩
  have h' := ((obedience_iff _).mp h).2.1
  norm_num at h'

#print axioms MathlibExt.GameTheory.HawkDovePayoffs.obedience_iff
#print axioms MathlibExt.GameTheory.HawkDovePayoffs.payoff_region
#print axioms MathlibExt.GameTheory.HawkDovePayoffs.unique_noDD
#print axioms MathlibExt.GameTheory.HawkDovePayoffs.welfare_at_gap

end MathlibExtTest.GameTheory.HawkDovePayoffs
