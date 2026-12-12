/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.LDpred2AutoGibbs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.RealSqrt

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

-- A retained inclusion indicator path (0,1) averages to 1/2, while the retained conditional
-- weights (1/3,1) reported for the same marker average to 2/3.
example : reportedPIP (K := 1) ![1 / 2, 1] (fun _ => 3) 1 (fun _ => 0) = 2 / 3 ∧
    inclusionFrequency (K := 2) ![![(0 : ℝ)], ![3]] 0 = 1 / 2 := by
  constructor
  · have h₀ : SpikeSlab.inclusion (1 / 2) 3 1 0 = 1 / 3 := by
      rw [SpikeSlab.inclusion_eq_inv_one_add_odds (by norm_num) (by norm_num) _ _ one_ne_zero]
      norm_num
    have h₁ : SpikeSlab.inclusion 1 3 1 0 = 1 := by
      rw [SpikeSlab.inclusion_eq_inv_one_add_odds zero_lt_one le_rfl _ _ one_ne_zero]
      simp
    change (∑ t : Fin 2, SpikeSlab.inclusion (![1 / 2, 1] t) 3 1 0) / 2 = 2 / 3
    rw [Fin.sum_univ_two]
    norm_num [h₀, h₁]
  · norm_num [inclusionFrequency, Finset.univ_fin2, Finset.filter_insert, Finset.filter_singleton]

-- Each column LD score is 1 + (1/2)², not one, and not the mean of its squared entries.
example : meanLDScore ld = 5 / 4 ∧
    polygenicityUpdate ld ![(0 : ℝ), 1] = betaMeasure (9 / 5) (9 / 5) := by
  norm_num [meanLDScore, polygenicityUpdate, polygenicityLaw, ld, Fin.sum_univ_two,
    Finset.univ_fin2, Finset.filter_insert, Finset.filter_singleton]

-- Reversed products [3,-1] must first be sorted. The type-7 endpoints interpolate, rather
-- than returning the two observed order statistics or clipping the negative lower endpoint.
example : predictiveInterval (K := 1) !![(1 : ℝ)] (fun _ => ![1]) ![![3], ![-1]] =
    (-9 / 10, 29 / 10) := by
  have hx : (fun t : Fin 2 => ldProduct !![(1 : ℝ)] ![1] (![![3], ![-1]] t)) =
      ![(3 : ℝ), -1] := by
    funext t
    fin_cases t <;> norm_num [ldProduct, Matrix.mulVec, dotProduct, Fin.sum_univ_one]
  let σ := Equiv.swap (0 : Fin 2) 1
  have hswap : (![(3 : ℝ), -1] : Fin 2 → ℝ) ∘ σ = ![-1, 3] := by
    funext i
    fin_cases i <;> simp [σ]
  have hmono : Monotone (![(-1 : ℝ), 3] : Fin 2 → ℝ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num at *
  have hs := (Tuple.comp_sort_eq_comp_iff_monotone (f := ![(3 : ℝ), -1]) (σ := σ)).2
    (hswap.symm ▸ hmono)
  rw [hswap] at hs
  have lo : ![(3 : ℝ), -1] (Tuple.sort ![(3 : ℝ), -1] 0) = -1 := congrFun hs.symm 0
  have hi : ![(3 : ℝ), -1] (Tuple.sort ![(3 : ℝ), -1] 1) = 3 := congrFun hs.symm 1
  norm_num [predictiveInterval, hx, lo, hi]
