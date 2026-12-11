/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.MetricOracleIntegration
import Mathlib.Tactic

/-! # Two sites with unequal weights

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012, §2.3, Proposition 2.25, pp. 24–25, considers all bounded score oracles. These two-point examples instead test the exact metric-promised radius. -/

open Cslib.Complexity.MetricOracleIntegration Finset
namespace MetricOracleIntegrationTest

noncomputable section

local instance sites : PseudoMetricSpace (Fin 2) :=
  PseudoMetricSpace.induced (fun i : Fin 2 ↦ (i.val : ℝ)/4) inferInstance

private noncomputable def cost (S : Finset (Fin 2)) : ℝ :=
  (3/4)*radius S 0 + (1/4)*radius S 1

-- First location has weight 3/4 and the sites are distance 1/4 apart. With one probe,
-- choosing the heavier site gives a radius of 1/16, versus 3/16 at the lighter site.
example : cost ∅ = 1/2 ∧ cost {0} = 1/16 ∧ cost {1} = 3/16 ∧ cost univ = 0 := by
  have inf2 (f : Fin 2 → ℝ) : univ.inf' univ_nonempty f = min (f 0) (f 1) := by
    apply le_antisymm (le_min (inf'_le _ (mem_univ _)) (inf'_le _ (mem_univ _)))
    apply le_inf'; intro j _; fin_cases j <;> simp
  have h₁ : dist (1 : Fin 2) 0 = 1/4 := by
    change dist (((1 : Fin 2).val : ℝ)/4) (((0 : Fin 2).val : ℝ)/4) = _
    norm_num [Real.dist_eq]
  have h₀ := (dist_comm (0 : Fin 2) 1).trans h₁
  norm_num [cost,clipped,inf2,h₁,h₀]

-- Constant data at zero on a queried site have a smaller compatible range than at 1/2:
-- at its neighbor the interval is [0,1/4], not [1/4,3/4].
example : lower {0} (fun _ : Fin 2 ↦ 0) 1 = 0 ∧ upper {0} (fun _ : Fin 2 ↦ 0) 1 = 1/4 := by
  have sup2 (f : Fin 2 → ℝ) : univ.sup' univ_nonempty f = max (f 0) (f 1) := by
    apply le_antisymm _ (max_le (le_sup' _ (mem_univ _)) (le_sup' _ (mem_univ _)))
    apply sup'_le; intro j _; fin_cases j <;> simp
  have h₁ : dist (1 : Fin 2) 0 = 1/4 := by
    change dist (((1 : Fin 2).val : ℝ)/4) (((0 : Fin 2).val : ℝ)/4) = _
    norm_num [Real.dist_eq]
  norm_num [lower,upper,sup2,h₁]

end
end MetricOracleIntegrationTest
