/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.RegressionCalibratedGRM
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section

open MeasureTheory ProbabilityTheory
open Domains.Biology.StatisticalGenetics.RegressionCalibratedGRM

namespace DomainsTest.Biology.StatisticalGenetics.RegressionCalibratedGRM

/-! ### The calibration slope

With `Cov(G, A) = 0.6` and `Var(A) = 0.8` the slope is `0.75`; a degenerate estimate, of variance
`0`, gives `0` by Lean's division convention. -/

example : calibrationSlope (3 / 5) (4 / 5) = 3 / 4 := by
  norm_num [calibrationSlope]

example (covGA : ℝ) : calibrationSlope covGA 0 = 0 := by
  simp [calibrationSlope]

/-! ### A two-individual example

`A` has diagonal `1.1` and off-diagonal `0.4`, and the slope is `0.75`: the calibrated matrix has
diagonal `1 + 0.75 * 0.1 = 1.075` and off-diagonal `0.3`. -/

/-- The estimated relationship matrix of the example: diagonal `1.1`, off-diagonal `0.4`. -/
noncomputable def A : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun j k => if j = k then 1.1 else 0.4

example : calibratedGRM (3 / 4) A 0 1 = 0.3 := by
  rw [calibratedGRM_apply_ne _ _ (by decide)]
  norm_num [A]

example : calibratedGRM (3 / 4) A 0 0 = 1.075 := by
  rw [calibratedGRM_apply_self]
  norm_num [A]

/-- An estimate with no inbreeding excess keeps the diagonal `1` under any slope. -/
example (β : ℝ) : calibratedGRM β A 0 0 = 1 + β * 0.1 := by
  rw [calibratedGRM_apply_self]
  norm_num [A]

/-- The calibrated matrix of a symmetric estimate is symmetric. -/
example (β : ℝ) : (calibratedGRM β A).IsSymm := by
  refine calibratedGRM_isSymm β A ?_
  ext j k
  fin_cases j <;> fin_cases k <;> simp [A, Matrix.transpose_apply]

/-- A slope of one leaves the estimate alone, and a slope of zero gives the identity matrix. -/
example : calibratedGRM 1 A = A ∧ calibratedGRM 0 A = (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
  ⟨calibratedGRM_one A, calibratedGRM_zero A⟩

/-! ### The Haseman–Elston slope -/

variable {Ω : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω} {D Astar : Ω → ℝ} {σg2 σP2 : ℝ}

/-- With the calibrated relationship in hand, the regression slope of the pairwise squared
difference is `-2 σ²_g`, whatever the phenotypic variance. -/
example [IsProbabilityMeasure μ] (hm : m ≤ m₀) (hAstar : StronglyMeasurable[m] Astar)
    (hD : MemLp D 2 μ) (hA : MemLp Astar 2 μ) (hvar : Var[Astar; μ] ≠ 0)
    (hcond : μ[D | m] =ᵐ[μ] fun ω => 2 * σP2 - 2 * σg2 * Astar ω) :
    cov[D, Astar; μ] / Var[Astar; μ] = -(2 * σg2) :=
  haseman_elston_slope hm hAstar hD hA hvar hcond

/-- A trait with no genetic variance gives a flat regression. -/
example [IsProbabilityMeasure μ] (hm : m ≤ m₀) (hAstar : StronglyMeasurable[m] Astar)
    (hD : MemLp D 2 μ) (hA : MemLp Astar 2 μ)
    (hcond : μ[D | m] =ᵐ[μ] fun ω => 2 * σP2 - 2 * 0 * Astar ω) :
    cov[D, Astar; μ] = 0 := by
  have := covariance_sqDiff_calibrated (σg2 := 0) (σP2 := σP2) hm hAstar hD hA hcond
  simpa using this

end DomainsTest.Biology.StatisticalGenetics.RegressionCalibratedGRM
