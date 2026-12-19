/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SparseBiasBoosterDirection
import Mathlib.Tactic

open MathlibExt.Complexity Finset
open scoped BigOperators

example (F : Finset (Fin 2) → ℝ) (rangeF : ∀ s, F s ∈ Set.Icc (0:ℝ) 1) (h : Monotone F) :=
  (sparse_bias_booster_direction (fun _ : Fin 2 => (1/10:ℝ)) (by intro i; norm_num) F rangeF h).2.1

namespace SparseBiasBoosterDirectionTest

private theorem univ_two : (univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide

private theorem compl_two : (∅ : Finset (Fin 2))ᶜ = {0, 1} ∧ ({0} : Finset (Fin 2))ᶜ = {1} ∧
    ({1} : Finset (Fin 2))ᶜ = {0} ∧ ({0, 1} : Finset (Fin 2))ᶜ = ∅ := by decide

private theorem sum_two (g : Finset (Fin 2) → ℝ) :
    ∑ s, g s = g ∅ + (g {0} + (g {1} + g {0, 1})) := by
  rw [univ_two, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_singleton]

-- Biases `p = (1/10, 1/5)` and `F(S) = |S|/2`: the mean is `3/20` and `d = 7/25`.
private noncomputable def p₁ : Fin 2 → ℝ := ![1 / 10, 1 / 5]
private noncomputable def half (s : Finset (Fin 2)) : ℝ := s.card / 2

example : (∑ s, ((∏ i ∈ s, p₁ i) * ∏ i ∈ sᶜ, (1 - p₁ i)) * half s) = 3 / 20 := by
  rw [sum_two, compl_two.1, compl_two.2.1, compl_two.2.2.1, compl_two.2.2.2]
  norm_num [p₁, half]

example : 1 - ∏ i, (1 - p₁ i) = 7 / 25 := by norm_num [Fin.prod_univ_two, p₁]

-- A singleton shifts the mean up by `7/20 > 7/25`; forcing all true shifts it up by `17/20`.
example : half {0} - 3 / 20 = 7 / 20 ∧ (7 / 25 : ℝ) < 7 / 20 ∧ half univ - 3 / 20 = 17 / 20 := by
  norm_num [half]

-- OR on two fair bits: the mean is `3/4 = d`. Forcing all false drops it by exactly `d`, but
-- forcing all true raises it by only `1/4`, so the hypothesis `d < |F s - avg|` must be strict.
private def orF (s : Finset (Fin 2)) : ℝ := if s = ∅ then 0 else 1

example : (∑ s, ((∏ _i ∈ s, (1 / 2 : ℝ)) * ∏ _i ∈ sᶜ, (1 - 1 / 2 : ℝ)) * orF s) = 3 / 4 := by
  rw [sum_two, compl_two.1, compl_two.2.1, compl_two.2.2.1, compl_two.2.2.2]
  norm_num [orF]

example : 1 - ∏ _i : Fin 2, (1 - 1 / 2 : ℝ) = 3 / 4 := by norm_num

example : |orF ∅ - 3 / 4| = 3 / 4 ∧ orF univ - 3 / 4 = 1 / 4 ∧
    ¬ |orF ∅ - 3 / 4| ≤ orF univ - 3 / 4 := by
  have h0 : orF ∅ = 0 := by simp [orF]
  have h : orF univ = 1 := by
    simp only [orF, show (univ : Finset (Fin 2)) ≠ ∅ by decide, ↓reduceIte]
  rw [h0, h]; norm_num

end SparseBiasBoosterDirectionTest
