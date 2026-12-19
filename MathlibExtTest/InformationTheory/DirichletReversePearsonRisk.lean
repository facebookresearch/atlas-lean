/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.DirichletReversePearsonRisk
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

open MeasureTheory ProbabilityTheory
open scoped BigOperators

example :
    let a : Fin 3 → ℝ := ![5, 2, 1]
    let D := dirichletMeasure (fun i => a i + 1)
    let u : Fin 3 → ℝ := ![5 / 8, 1 / 4, 1 / 8]
    let q : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]
    let R := fun z : Fin 3 → ℝ => ∫ p, ∑ i, (z i - p i) ^ 2 / p i ∂D
    R u = 1 / 4 ∧ R q = 7 / 16 := by
  intro a D u q R
  have ha (i : Fin 3) : 0 < a i := by fin_cases i <;> norm_num [a]
  have h := InformationTheory.dirichlet_reverse_pearson_risk (m := 2) a ha
  have hB : (∑ i, a i) = 8 := by norm_num [a, Fin.sum_univ_three]
  have hu : (fun i => a i / (∑ j, a j)) = u := by
    funext i
    rw [hB]
    fin_cases i <;> norm_num [a, u]
  have hmin : R u = 1 / 4 := by
    have e := h.2.2.1
    change R (fun i => a i / (∑ j, a j)) = (2 : ℝ) / (∑ j, a j) at e
    rw [hu, hB] at e
    norm_num at e
    exact e
  have hq0 (i : Fin 3) : 0 ≤ q i := by fin_cases i <;> norm_num [q]
  have hq1 : (∑ i, q i) = 1 := by norm_num [q, Fin.sum_univ_three]
  have e := (h.2.2.2 q hq0 hq1).1
  change R q = R (fun i => a i / (∑ j, a j)) +
    ((∑ j, a j) + 2) * (∑ i, (q i - a i / (∑ j, a j)) ^ 2 / a i) at e
  rw [hu, hB, hmin] at e
  norm_num [Fin.sum_univ_three, a, q] at e
  exact ⟨hmin, e⟩
