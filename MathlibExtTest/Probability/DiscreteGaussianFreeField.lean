/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.DiscreteGaussianFreeField
import Mathlib.Combinatorics.SimpleGraph.Hasse

/-! # A two-dimensional field pinned at both ends of a weighted path -/

open MeasureTheory ProbabilityTheory SimpleGraph
open WantedExt.Probability.DiscreteGaussianFreeField
open scoped Matrix

private abbrev G := pathGraph 4
private abbrev B : Finset (Fin 4) := {0, 3}
private abbrev I := Interior B
private def left : I := ⟨1, by decide⟩
private def right : I := ⟨2, by decide⟩

-- The successive conductances are 2, 3 and 5. Negative off-edge entries must not enter
-- either the quadratic form or the diagonal of the grounded matrix.
private def weight (i j : Fin 4) : ℝ :=
  if G.Adj i j then (if min i j = 0 then 2 else if min i j = 1 then 3 else 5) else -19

private lemma energy_exact (h : I → ℝ) :
    energy G weight (zeroExtension B h) =
      2 * h left ^ 2 + 3 * (h left - h right) ^ 2 + 5 * h right ^ 2 := by
  norm_num [energy, zeroExtension, G, B, weight, pathGraph_adj, Fin.sum_univ_four, left, right]
  ring

example :
    (dirichletLaplacian G weight B) left left = 5 ∧
    (dirichletLaplacian G weight B) left right = -3 ∧
    (dirichletLaplacian G weight B) right right = 8 ∧
    ∃ μ : Measure (I → ℝ), IsProbabilityMeasure μ ∧ IsGaussian μ ∧
      (∫ h, h ∂μ) = 0 ∧ HasGaussianLaw (zeroExtension B) μ ∧
      ∃ a : ℝ, 0 < a ∧ μ = volume.withDensity (fun h ↦ ENNReal.ofReal
        (a * Real.exp (-(2 * h left ^ 2 + 3 * (h left - h right) ^ 2 + 5 * h right ^ 2) / 2))) := by
  have symm (i j : Fin 4) (h : G.Adj i j) : weight i j = weight j i := by
    simp [weight, h, h.symm, min_comm i j]
  have pos (i j : Fin 4) (h : G.Adj i j) : 0 < weight i j := by
    unfold weight; rw [ite_eq_left h]; split_ifs <;> norm_num
  obtain ⟨_, _, _, _, μ, prob, gauss, _, mean, extGauss, _, _, _, a, ha, dens⟩ :=
    discreteGaussianFreeField G (connected_pathGraph_add_one 3) weight symm pos B
      ⟨0, by decide⟩ (by decide)
  refine ⟨?_, ?_, ?_, μ, prob, gauss, mean, extGauss, a, ha, ?_⟩
  · norm_num [dirichletLaplacian, Matrix.diagonal_apply, weight, left, G, pathGraph_adj,
      Fin.sum_univ_four]
  · norm_num [dirichletLaplacian, Matrix.diagonal_apply, weight, left, right, G, pathGraph_adj,
      Fin.sum_univ_four]
  · norm_num [dirichletLaplacian, Matrix.diagonal_apply, weight, right, G, pathGraph_adj,
      Fin.sum_univ_four]
  · simpa only [energy_exact] using dens
