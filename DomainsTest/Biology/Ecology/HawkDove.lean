/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.HawkDove
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Checks for the Hawk–Dove game with cheap fights -/

open Matrix
open Domains.Biology.Ecology.HawkDove
open MathlibExt.Biology.Dynamics.Replicator (IsESS)

-- With `V = 2` and `C = 4` the payoff matrix is the Hawk–Dove matrix `!![-1, 2; 0, 1]` of the
-- replicator-stability tests, whose interior ESS is `(1/2, 1/2)`.
example : payoffMatrix 2 4 = !![-1, 2; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [payoffMatrix]

-- At the boundary `V = C`, pure Hawk is an ESS ...
example : IsESS (payoffMatrix 1 1) ![1, 1 - 1] :=
  (isESS_iff_of_le 1 1 one_pos le_rfl 1).2 rfl

-- ... although Dove earns as much as Hawk against Hawk, so only the second ESS condition holds.
example : ![0, 1] ⬝ᵥ payoffMatrix 1 1 *ᵥ ![1, 0] = ![1, 0] ⬝ᵥ payoffMatrix 1 1 *ᵥ ![1, 0] := by
  simp [payoffMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

-- With `V > C`, neither pure Dove nor the even mix is an ESS, and no vector off the simplex is.
example : ¬ IsESS (payoffMatrix 3 2) ![0, 1 - 0] := by
  rw [isESS_iff_of_le 3 2 (by norm_num) (by norm_num)]
  norm_num

example : ¬ IsESS (payoffMatrix 3 2) ![1 / 2, 1 - 1 / 2] := by
  rw [isESS_iff_of_le 3 2 (by norm_num) (by norm_num)]
  norm_num

example : ¬ IsESS (payoffMatrix 3 2) ![2, 1 - 2] := by
  rw [isESS_iff_of_le 3 2 (by norm_num) (by norm_num)]
  norm_num

-- Pure Dove `(0, 1)` is a mixed strategy different from pure Hawk.
private lemma dove_mem_and_ne :
    ((∀ i, 0 ≤ (![0, 1] : Fin 2 → ℝ) i) ∧ ∑ i, (![0, 1] : Fin 2 → ℝ) i = 1) ∧
      (![0, 1] : Fin 2 → ℝ) ≠ ![1, 1 - 1] := by
  refine ⟨⟨fun i => by fin_cases i <;> simp, by simp [Fin.sum_univ_two]⟩, fun h => ?_⟩
  have h0 := congr_fun h 0
  norm_num at h0

-- `C ≤ V` is needed: with `V = 2 < C = 4`, Dove earns more than Hawk against Hawk.
example : ¬ IsESS (payoffMatrix 2 4) ![1, 1 - 1] := by
  intro h
  rcases h.2 _ dove_mem_and_ne.1 dove_mem_and_ne.2 with h1 | ⟨h1, -⟩ <;>
    norm_num [payoffMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1

-- `0 < C` is needed: with `V = C = 0` every payoff is `0`, and no strategy is an ESS.
example : ¬ IsESS (payoffMatrix 0 0) ![1, 1 - 1] := by
  intro h
  rcases h.2 _ dove_mem_and_ne.1 dove_mem_and_ne.2 with h1 | ⟨-, h1⟩ <;>
    norm_num [payoffMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1
