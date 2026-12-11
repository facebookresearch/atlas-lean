/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.CollectiveGrowthMap
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the collective growth map

* With growth rates `(2, 1)` and every competition coefficient `1`, a growth phase of duration
  `1/4` from `1/10` particles satisfies `B m e^{r₀ T} < 1 - r₁/r₀`, so every colour in `(0, 1)`
  increases and the all-red colour `1` is locally attracting relative to `[0, 1]`.
* With growth rates `(2, 1)` and competition matrix `[[1, 1/2], [1/2, 1]]`, the two types coexist:
  the colour after a long growth phase from colour `1/4` tends to the coexistence colour `1/2`,
  the coexistence equilibrium `(2/3, 2/3)` is a zero of the field, and the colours `0` and `1` are
  fixed.
* With competition matrix `[[1, 1], [2, 1]]`, the red type alone, at `(1, 0)`, has a Hurwitz
  Jacobian matrix, since `a₀₀ = 1 < 2 = a₁₀`.
-/

namespace DomainsTest.Biology.Dynamics.CollectiveGrowthMap

open Domains.Biology.Dynamics.CollectiveGrowthMap
open MathlibExt.Biology.Dynamics.ReplicatorLotkaVolterra (lvField)
open MathlibExt.Dynamics.FixedPointStability (IsLocallyAttractingOn)
open Filter Topology Set

/-- The growth rates `(2, 1)`: red grows faster. -/
noncomputable def r : Fin 2 → ℝ := ![2, 1]

theorem r_pos (i : Fin 2) : 0 < r i := by
  fin_cases i <;> norm_num [r]

/-- Every competition coefficient equal to `1`. -/
def ones : Matrix (Fin 2) (Fin 2) ℝ := fun _ _ => 1

example : (∀ φ ∈ Ioo (0 : ℝ) 1, φ < growthMap r ones φ (1 / 4) (1 / 10)) ∧
    IsLocallyAttractingOn (fun φ => growthMap r ones φ (1 / 4) (1 / 10)) (Icc 0 1) 1 := by
  have hcond : 1 / 10 * 1 * Real.exp (r 0 * (1 / 4)) < 1 - r 1 / r 0 := by
    have e1 : r 0 * (1 / 4) = 1 / 2 := by norm_num [r]
    have e2 : 1 - r 1 / r 0 = 1 / 2 := by norm_num [r]
    rw [e1, e2]
    have h1 : Real.exp (1 / 2) ≤ Real.exp 1 := Real.exp_le_exp.2 (by norm_num)
    have h2 := Real.exp_one_lt_d9
    linarith
  obtain ⟨h, hs, -⟩ := (growthMap_fixedPoints (r := r) (a := ones) (by norm_num [r])
    (by norm_num [r]) (fun _ _ => by norm_num [ones])).2.2.1 (1 / 4) (1 / 10) 1
    (by norm_num) (by norm_num) (fun _ _ => le_rfl) hcond
  exact ⟨h, hs⟩

/-- A competition matrix with coexistence: `a₀₁ = 1/2 < 1 = a₁₁` and `a₁₀ = 1/2 < 1 = a₀₀`. -/
noncomputable def coex : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1 / 2; 1 / 2, 1]

theorem coex_nonneg (i j : Fin 2) : 0 ≤ coex i j := by
  fin_cases i <;> fin_cases j <;> norm_num [coex]

example : Tendsto (fun T => growthMap r coex (1 / 4) T 1) atTop (𝓝 (1 / 2)) := by
  have h := ((growthMap_fixedPoints (r := r) (a := coex) (by norm_num [r]) (by norm_num [r])
    coex_nonneg).2.2.2.2 (by norm_num [coex]) (by norm_num [coex]) 1 one_pos).1 (1 / 4)
    (by norm_num)
  have hx : (coex 1 1 - coex 0 1) / ((coex 0 0 + coex 1 1) - (coex 1 0 + coex 0 1)) = 1 / 2 := by
    norm_num [coex]
  rwa [hx] at h

example : lvField r (interaction r coex) ![2 / 3, 2 / 3] = 0 := by
  funext i
  fin_cases i <;>
    norm_num [lvField, interaction, r, coex, Fin.sum_univ_two]

example : growthMap r coex 0 1 1 = 0 ∧ growthMap r coex 1 1 1 = 1 := by
  obtain ⟨h0, h1, -⟩ := (growthMap_fixedPoints (r := r) (a := coex) (by norm_num [r])
    (by norm_num [r]) coex_nonneg).2.1 1 1 one_pos one_pos
  exact ⟨h0, h1⟩

/-- A competition matrix where red excludes blue: `a₀₀ = 1 < 2 = a₁₀`. -/
noncomputable def excl : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 2, 1]

example : (jacobian r excl ![1 / excl 0 0, 0]).IsHurwitz := by
  have hnn : ∀ i j, 0 ≤ excl i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [excl]
  exact ((competitiveLV_equilibria r_pos hnn).2.2.1 (by norm_num [excl])).2.2
    (by norm_num [excl])

end DomainsTest.Biology.Dynamics.CollectiveGrowthMap
