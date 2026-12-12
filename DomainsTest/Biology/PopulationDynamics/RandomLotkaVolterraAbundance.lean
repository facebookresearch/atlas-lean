/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.RandomLotkaVolterraAbundance
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Checks on boundary equilibria and the Gaussian input law -/

open LotkaVolterraAbundance MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator

-- Without interactions every positive growth rate survives; extinction is not necessary.
example (n : ℕ) : equilibrium (0 : Matrix (Fin n) (Fin n) ℝ) 1 = 1 := by
  symm
  apply (isEquilibrium_iff_eq (by simp)).mp
  rw [isEquilibrium_iff_fixedPoint]
  simp

-- Inhibition can drive a species with strictly positive growth to zero.
example : IsEquilibrium (!![0, -(1/2); -(1/2), 0] : Matrix (Fin 2) (Fin 2) ℝ)
    ![1, 1/10] ![1, 0] := by
  rw [isEquilibrium_iff_fixedPoint]
  intro i
  fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply]

-- Zero velocity alone does not imply non-invasibility.
example : ¬ IsEquilibrium (0 : Matrix (Fin 1) (Fin 1) ℝ) 1 0 := by
  intro h
  have hi := (isEquilibrium_iff_fixedPoint _ _ _).1 h 0
  norm_num at hi

-- Norm exactly one uses the paper's zero-extension convention.
example : equilibrium (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 = 0 := by
  simp [equilibrium]

-- With deterministic growth, the Gaussian mixture has just one component.
example (r s : ℝ) {S : Set ℝ} (hS : MeasurableSet S) :
    (inputLaw (diracProba r) s : Measure ℝ) S =
      gaussianReal r (NNReal.mk (s ^ 2) (sq_nonneg s)) S := by
  exact (inputLaw_apply (diracProba r) s hS).trans (lintegral_dirac _ _)
