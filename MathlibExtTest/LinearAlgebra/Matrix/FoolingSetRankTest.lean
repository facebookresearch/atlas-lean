/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.FoolingSetRank

open Filter
open scoped Topology

/-!
# Clients of the fooling-set matrix rank theorems

The existential specializations check the public API at concrete prime fields. They do not
compute the entries of the existential witnesses.
-/

-- Exponent zero gives a size-three, rank-two matrix over the smallest prime field.
private theorem exists_fooling_set_matrix_at_two_zero :
    ∃ M : Matrix (Fin 3) (Fin 3) (ZMod 2),
      (∀ i, M i i = 1) ∧ (∀ i j, i ≠ j → M i j * M j i = 0) ∧ M.rank = 2 :=
  Matrix.exists_foolingSetMatrix_prime_power 2 0 (by decide)

-- A positive exponent in odd characteristic gives a different size and rank.
private theorem exists_fooling_set_matrix_at_three_one :
    ∃ M : Matrix (Fin 13) (Fin 13) (ZMod 3),
      (∀ i, M i i = 1) ∧ (∀ i j, i ≠ j → M i j * M j i = 0) ∧ M.rank = 4 :=
  Matrix.exists_foolingSetMatrix_prime_power 3 1 (by decide)

private theorem exists_fooling_set_matrix_family_at_two :
    ∃ (n : ℕ → ℕ) (M : (t : ℕ) → Matrix (Fin (n t)) (Fin (n t)) (ZMod 2)),
      (∀ t, (∀ i, M t i i ≠ 0) ∧
        (∀ i j, i ≠ j → M t i j * M t j i = 0)) ∧
      Tendsto n atTop atTop ∧
      Tendsto (fun t => (n t : ℝ) / ((M t).rank : ℝ) ^ 2) atTop (𝓝 1) :=
  Matrix.foolingSetMatrix_rank_ratio_tendsto 2 (by decide)

-- Standalone negative example: unit diagonal alone does not force the off-diagonal condition.
private theorem all_ones_matrix_not_fooling :
    let M : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of (fun _ _ => 1)
    (∀ i, M i i = 1) ∧ ¬ (∀ i j, i ≠ j → M i j * M j i = 0) := by
  dsimp
  refine ⟨fun _ => rfl, ?_⟩
  intro h
  have h₀₁ := h 0 1 (by decide)
  change (1 : ZMod 2) * 1 = 0 at h₀₁
  exact one_ne_zero (by simpa only [one_mul] using h₀₁)

-- Standalone negative example at p = 1, t = 0 if the primality premise is removed.
private theorem no_rank_two_matrix_over_zmod_one :
    ¬ ∃ M : Matrix (Fin 3) (Fin 3) (ZMod 1),
      (∀ i, M i i = 1) ∧ (∀ i j, i ≠ j → M i j * M j i = 0) ∧ M.rank = 2 := by
  rintro ⟨M, _, _, hrank⟩
  exact (by decide : (1 : ℕ) ≠ 2) ((Matrix.rank_subsingleton M).symm.trans hrank)
