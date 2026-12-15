/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.RobustIsothermalTheorem
import Mathlib.Tactic.NormNum

/-!
# Tests for the robust isothermal theorem

* On the uniform graph with two vertices, which is doubly stochastic and irreducible, a single
  mutant fixes with probability `2/3` for fitness `2` and `1/2` for fitness `1`, from either vertex.
* On the directed two-cycle with weights `1` (from `0` to `1`) and `3/2` (from `1` to `0`), the cut
  ratios are `2/3` and `3/2`, so the robust isothermal theorem applies with `ε = 1/2`.
* The well-mixed fixation probability of a single mutant among two individuals is `1/2` at
  fitness `1` and `2/3` at fitness `2`, and `2/3 - 1/2 ≤ log 2`.
-/

namespace DomainsTest.Biology.Ecology.RobustIsothermalTheorem

open Finset Domains.Biology.Ecology.RobustIsothermalTheorem
open WantedExt.Biology.Ecology.IsothermalTheoremWanted (IsFixationFunction)
open MathlibExt.Biology.PopulationGenetics.Moran (moranFixation)

private noncomputable def uniformTwo : Matrix (Fin 2) (Fin 2) ℝ := fun _ _ => 1 / 2

private theorem uniformTwo_fixation {r : ℝ} (hr : 0 < r) (φ : Finset (Fin 2) → ℝ)
    (hφ : IsFixationFunction r uniformTwo φ) (v : Fin 2) : φ {v} = moranFixation r 2 1 := by
  have h := (isothermal_theorem (N := 2) (W := uniformTwo) (by norm_num)
    (fun i j => by norm_num [uniformTwo]) (fun i => by norm_num [uniformTwo, Fin.sum_univ_two])
    (fun j => by norm_num [uniformTwo, Fin.sum_univ_two])
    (fun i j => ⟨1, by norm_num [uniformTwo]⟩) hr).2 φ hφ
  rw [h.1 {v}, card_singleton]

example (φ : Finset (Fin 2) → ℝ) (hφ : IsFixationFunction 2 uniformTwo φ) (v : Fin 2) :
    φ {v} = 2 / 3 := by
  rw [uniformTwo_fixation (by norm_num) φ hφ v]
  norm_num [moranFixation]

example (φ : Finset (Fin 2) → ℝ) (hφ : IsFixationFunction 1 uniformTwo φ) (v : Fin 2) :
    φ {v} = 1 / 2 := by
  rw [uniformTwo_fixation (by norm_num) φ hφ v]
  norm_num [moranFixation]

private noncomputable def cycleTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then 3 / 2 else 0

private theorem cycleTwo_ratio (S : Finset (Fin 2)) (hS0 : S ≠ ∅) (hSU : S ≠ univ) :
    |outWeight cycleTwo S / inWeight cycleTwo S - 1| ≤ 1 / 2 := by
  have hS : S = {0} ∨ S = {1} := by
    fin_cases S <;> first
      | (left; rfl) | (right; rfl) | (exfalso; exact hS0 rfl) | (exfalso; exact hSU (by decide))
  rcases hS with rfl | rfl
  · norm_num [outWeight, inWeight, cycleTwo, abs_le]
  · norm_num [outWeight, inWeight, cycleTwo, abs_le]

example {r : ℝ} (hr : 0 < r) :
    (∃ φ, IsEdgeFixationFunction r cycleTwo φ) ∧ ∀ φ, IsEdgeFixationFunction r cycleTwo φ →
      ∀ v, |φ {v} - moranFixation r 2 1| ≤ 1 / 2 := by
  obtain ⟨hex, h⟩ := robust_isothermal_theorem_edge (N := 2) (W := cycleTwo) (by norm_num)
    (fun i j => by fin_cases i <;> fin_cases j <;> norm_num [cycleTwo]) (by norm_num)
    (by norm_num) cycleTwo_ratio hr
  exact ⟨hex, fun φ hφ => (h φ hφ).1⟩

example : moranFixation 2 2 1 - moranFixation 1 2 1 ≤ Real.log (2 / 1) :=
  moranFixation_one_sub_le_log (by norm_num) (by norm_num) (by norm_num)

example : moranFixation 2 2 1 - moranFixation 1 2 1 = 1 / 6 := by
  norm_num [moranFixation]

end DomainsTest.Biology.Ecology.RobustIsothermalTheorem
