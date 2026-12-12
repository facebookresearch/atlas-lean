/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.LightTrafficEfficiency
import Mathlib.Tactic

open Finset MathlibExt.GameTheory.SelfishRouting
open RoutingInstance

-- One road costs 1, the other costs its load. Both coefficients may vanish on different roads.
example : ∃ ε > (0 : ℝ), ∀ (M : ℝ) (f g : Fin 2 → ℝ), M < ε →
    pigou.IsFeasible (fun _ => M) f → pigou.IsWardrop f →
    pigou.IsFeasible (fun _ => M) g → pigou.cost f ≤ pigou.cost g := by
  obtain ⟨ε, pos, h⟩ := exists_light_traffic_efficiency pigou ![1, 0] ![0, 1]
    (by intro e; fin_cases e <;> norm_num) (by intro e; fin_cases e <;> norm_num)
    (d := 1) (by norm_num) (by intro e x _; fin_cases e <;> simp [pigou])
  exact ⟨ε, pos, fun M f g lt hf wf hg => (h _ f (by simpa using lt) hf wf g hg).2⟩

private theorem cost_at (x y : ℝ) : pigou.cost ![x, y] = x + y ^ 2 := by
  simp only [cost, pigou_edgeFlow, Fin.sum_univ_two]
  simp [pigou, pow_two]

-- There really is a traffic threshold: for M in [0,1], putting everything on the
-- variable road always satisfies Wardrop, but it minimizes total time exactly up to 1/2.
example (M : ℝ) (hM : M ∈ Set.Icc (0 : ℝ) 1) :
    pigou.IsWardrop ![0, M] ∧ ((∀ z ∈ Set.Icc (0 : ℝ) M,
      pigou.cost ![0, M] ≤ pigou.cost ![z, M - z]) ↔ M ≤ 1 / 2) := by
  refine ⟨?_, ?_⟩
  · intro p q _ hp
    simp only [pathLatency, pigou_edgeFlow]
    fin_cases p <;> fin_cases q <;> simp [pigou] at *; grind
  constructor
  · intro opt; by_contra! lt
    obtain h := opt (M - 1 / 2) ⟨by linarith, by linarith⟩
    rw [cost_at, cost_at] at h; nlinarith [sq_pos_of_pos (sub_pos.mpr lt)]
  · intro low z hz; rw [cost_at, cost_at]
    nlinarith [mul_nonneg hz.1 (show 0 ≤ 1 - 2 * M by linarith), sq_nonneg z]
