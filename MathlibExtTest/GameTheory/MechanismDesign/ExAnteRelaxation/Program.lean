/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.Program
import Mathlib.Tactic.NormNum

/-! # Feasible marginal sale probabilities and the two-bidder program -/

open Set MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation

-- The ex ante relaxation of two uniform bidders is `1/2`, attained only at `(1/2, 1/2)`.
example : exAnteRevenue (fun _ : Fin 2 => uniformRevenueCurve) = 1 / 2 :=
  exAnteRevenue_uniformTwo

example (q : Fin 2 → ℝ) (h : ∑ i, uniformRevenueCurve (q i) = 1 / 2) : q = fun _ => 1 / 2 :=
  uniformTwo_eq_half_of_attains h

-- The supremum need not be attained: a concave curve that drops at `q = 1`.
example : exAnteRevenue (fun _ : Unit => jumpCurve) = 1 ∧
    ∀ q : Unit → ℝ, IsExAnteFeasible q → ∑ i, jumpCurve (q i) < 1 :=
  exAnteRevenue_jump_not_attained

example : ConcaveOn ℝ (Icc 0 1) jumpCurve := concaveOn_jumpCurve

-- Feasibility: `(1/2, 1/2)` is feasible, `(1, 1)` is not.
example : IsExAnteFeasible (fun _ : Fin 2 => (1 / 2 : ℝ)) ∧
    ¬ IsExAnteFeasible (fun _ : Fin 2 => (1 : ℝ)) := by
  refine ⟨⟨fun _ => by norm_num, by norm_num [Fin.sum_univ_two]⟩, fun h => ?_⟩
  have := h.2
  norm_num [Fin.sum_univ_two] at this

-- Attainment for continuous curves, used on the two-uniform program: the maximizer is `(1/2, 1/2)`.
example : ∃ q : Fin 2 → ℝ, IsExAnteFeasible q ∧ q = fun _ => 1 / 2 := by
  obtain ⟨q, hq, h⟩ := exists_eq_exAnteRevenue (R := fun _ : Fin 2 => uniformRevenueCurve)
    fun _ => (continuous_id.mul (continuous_const.sub continuous_id)).continuousOn
  exact ⟨q, hq, uniformTwo_eq_half_of_attains (h.trans exAnteRevenue_uniformTwo)⟩
