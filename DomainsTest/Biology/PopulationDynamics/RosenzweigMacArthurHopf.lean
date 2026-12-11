/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.RosenzweigMacArthurHopf
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Boundary cases and both sides of the enrichment threshold -/

@[expose] public section

open Domains.Biology.PopulationDynamics.RosenzweigMacArthur
open MathlibExt.Biology.Dynamics.PlanarStability
open MathlibExt.Analysis.ODE

-- With r = 1/2, h = 1, crossing b = 3 takes H from the attracting to the repelling side.
example : capacityPredation 1 2 > hopfThreshold (1 / 2) ∧
    capacityPredation 1 3 = hopfThreshold (1 / 2) ∧
    capacityPredation 1 4 < hopfThreshold (1 / 2) := by norm_num [capacityPredation, hopfThreshold]

example : IsLocallyExponentiallyStable (field (1 / 2) (1 / 2) 1) (coexistence (1 / 2) (1 / 2)) :=
  (stable_coexistence (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [hopfThreshold]) (by norm_num)).1

example : IsLocallyExponentiallyStable (-(field (1 / 4) (1 / 2) 1)) (coexistence (1 / 4) (1 / 2)) :=
  (repelling_coexistence (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [hopfThreshold])).1

example : ¬ IsLyapunovStable (field (1 / 4) (1 / 2) 1) (coexistence (1 / 4) (1 / 2)) :=
  unstable_coexistence (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [hopfThreshold])

-- At the crossing the complex eigenvalues have frequency √(1/6), including the factor r.
example : let J := jacobian (1 / 3) (1 / 2) 1 (coexistence (1 / 3) (1 / 2))
    J.trace = 0 ∧ J.det = 1 / 6 := by
  norm_num [jacobian, coexistence, preyStar, Matrix.trace_fin_two, Matrix.det_fin_two]

-- At the collision H = 1, no strictly positive equilibrium survives.
example : ¬ ∃ x : Fin 2 → ℝ, (0 < x 0 ∧ 0 < x 1) ∧ field 1 (1 / 2) 1 x = 0 := by
  rintro ⟨x, ⟨hu, hv⟩, hx⟩
  rcases (equilibrium_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) hu.le).1 hx with
    h | h | h <;> rw [h] at hv <;> norm_num [coexistence, preyStar] at hv

-- At the other boundary coexistence hits the prey axis, with zero determinant.
example : coexistence 1 (1 / 2) = ![1, 0] ∧ (jacobian 1 (1 / 2) 1 ![1, 0]).det = 0 := by
  norm_num [coexistence, preyStar, jacobian, Matrix.det_fin_two]

example : field (1 / 4) (1 / 2) 1 ![1 / 4, 3 / 8] = 0 := by
  funext i; fin_cases i <;> norm_num [field]
