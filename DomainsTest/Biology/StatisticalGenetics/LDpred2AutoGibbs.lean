/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.LDpred2AutoGibbs
import Mathlib.LinearAlgebra.Matrix.Notation

/-! # Tests: LD correction, the two scales of effects, and draws of the architecture statistics -/

@[expose] public section

open MeasureTheory ProbabilityTheory StatisticalGenetics.LDpred2Auto
open Cslib.MachineLearning.Bayesian
open scoped NNReal Matrix

private noncomputable def ld : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1 / 2; 1 / 2, 1]

-- Off-diagonal LD changes the residual at the first site; its previous effect does not enter.
example : residual ld ![3, 0] ![8, 2] 0 = 2 := by
  norm_num [StatisticalGenetics.LDpred2Auto.residual, ld, Finset.univ_fin2]

-- The neutral allele-scale model and the original standardized-effect model are different.
example : slabVariance 4 (1 / 2) 0 = 1 ∧ slabVariance 4 (1 / 2) (-1) = 4 := by
  norm_num [slabVariance]

-- Equal draws give a quadratic form; even with a genuine correlation matrix a cross-draw
-- sample can be negative. It is not itself a squared correlation.
example : ldProduct ld ![1, 1] ![1, 1] = 3 ∧ ldProduct ld ![1, 0] ![0, -1] = -(1 / 2) := by
  norm_num [ldProduct, ld, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

-- With one active marker, two in total and mean LD score two, both shapes are 3/2.
example : polygenicityLaw ![(0 : ℝ), 1] 2 = betaMeasure (3 / 2) (3 / 2) := by
  norm_num [polygenicityLaw, Finset.univ_fin2, Finset.filter_insert, Finset.filter_singleton]

-- With an inclusive prior (p = 1), the actual coordinate update is a single Gaussian,
-- here with nonzero residual, posterior mean one and posterior variance one half.
example : coordinateLaw 1 1 1 2 = gaussianReal 1 (1 / 2) := by
  rw [coordinateLaw, SpikeSlab.inclusion_eq_inv_one_add_odds zero_lt_one le_rfl _ _ one_ne_zero]
  norm_num [SpikeSlab.mixture, normalPostMean, normalPostVar]

-- Without an active site the bootstrap likelihood is constant; an endpoint of the variance box
-- can then be a maximizer, not only an interior parameter choice.
example : IsArchitectureFit (M := 0) (fun _ => 0) (fun _ => ⟨1, by norm_num⟩)
    ⟨2, by norm_num⟩ id (0, 1) := by
  constructor
  · norm_num [Set.mem_prod, Set.mem_Icc]
  · apply isMaxOn_iff.mpr
    intro q _
    simp

-- Among two retained samples, the first marker is present in just one.
example : inclusionFrequency (K := 2) ![![(0 : ℝ)], ![3]] 0 = 1 / 2 := by
  norm_num [inclusionFrequency, Finset.univ_fin2, Finset.filter_insert, Finset.filter_singleton]
