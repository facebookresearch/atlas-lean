/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Approximation.SparseEnergyBound

/-!
# Sparse energy bound examples

The row `(1, 1)` has upper restricted isometry constant zero at order one, while it
increases the Euclidean norm of the vector `(1, 1)`. These examples exercise the
public bound and illustrate why the tail term and the positive order matter.
-/

noncomputable section

open scoped BigOperators

private def sensingRow : Matrix (Fin 1) (Fin 2) ℂ := fun _ _ => 1

private def denseSignal : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 (fun _ => 1)

private lemma norm_sensingRow_apply (z : EuclideanSpace ℂ (Fin 2)) :
    ‖Matrix.toEuclideanLin sensingRow z‖ = ‖z 0 + z 1‖ := by
  rw [EuclideanSpace.norm_eq]
  simp [Matrix.toLpLin_apply, sensingRow, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Real.sqrt_sq (norm_nonneg _)]

private lemma sensingRow_upper {S : Finset (Fin 2)} (hS : S.card ≤ 1)
    (z : EuclideanSpace ℂ (Fin 2)) (hz : ∀ i ∉ S, z i = 0) :
    ‖Matrix.toEuclideanLin sensingRow z‖ ≤ ‖z‖ := by
  rw [norm_sensingRow_apply, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  by_cases h0 : (0 : Fin 2) ∈ S
  · have h1 : (1 : Fin 2) ∉ S := fun h1 =>
      (by decide : (0 : Fin 2) ≠ 1) (Finset.card_le_one.mp hS 0 h0 1 h1)
    simp [hz 1 h1, Real.sqrt_sq (norm_nonneg _)]
  · simp [hz 0 h0, Real.sqrt_sq (norm_nonneg _)]

-- A client at the smallest positive order, evaluated on a vector with two nonzero coordinates.
private theorem denseSignal_energy_bound :
    ‖Matrix.toEuclideanLin sensingRow denseSignal‖ ≤ ‖denseSignal‖ + 2 := by
  simpa [denseSignal, Fin.sum_univ_two] using
    Matrix.norm_toEuclideanLin_le_of_sparse sensingRow 1 (by decide) 0 le_rfl
      (fun S hS z hz => by simpa using sensingRow_upper hS z hz) denseSignal

private lemma norm_sensingRow_dense : ‖Matrix.toEuclideanLin sensingRow denseSignal‖ = 2 := by
  rw [norm_sensingRow_apply]
  change ‖(1 : ℂ) + 1‖ = 2
  rw [one_add_one_eq_two]
  exact Complex.norm_two

private lemma norm_denseSignal : ‖denseSignal‖ = Real.sqrt 2 := by
  rw [EuclideanSpace.norm_eq]
  simp [denseSignal]

-- Standalone counterexample at order zero. The sparse premise sees only the zero vector,
-- and the totalized division by `√0` makes the right-hand tail term vanish.
private theorem order_zero_counterexample :
    (∀ S : Finset (Fin 2), S.card ≤ 0 → ∀ z : EuclideanSpace ℂ (Fin 2),
      (∀ i ∉ S, z i = 0) → ‖Matrix.toEuclideanLin sensingRow z‖ ≤ ‖z‖) ∧
    ¬ ‖Matrix.toEuclideanLin sensingRow denseSignal‖ ≤
      ‖denseSignal‖ + (∑ i, ‖denseSignal i‖) / Real.sqrt 0 := by
  refine ⟨fun S hS z hz => sensingRow_upper (hS.trans (Nat.zero_le _)) z hz, ?_⟩
  rw [norm_sensingRow_dense, norm_denseSignal, Real.sqrt_zero, div_zero, add_zero]
  exact not_le_of_gt ((Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)).2 (by norm_num))
