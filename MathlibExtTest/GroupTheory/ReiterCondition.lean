/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fintype.Perm
import MathlibExt.GroupTheory.LeftInvariantMeanFinite
import MathlibExt.GroupTheory.ReiterCondition

/-! # Tests for Reiter's condition -/

open MetaMathlibExt MathlibExt.GroupTheory.ReiterConditionWanted
open scoped ENNReal

namespace MathlibExtTest.GroupTheory.ReiterCondition

-- S₃ is nonabelian of order six. A finite group admits a left-invariant mean, so the
-- forward direction yields Reiter's condition `(P_2)` for every finite set and `ε > 0`.
example (h2 : (2:ℝ≥0∞) < ∞) (F : Finset (Equiv.Perm (Fin 3))) (ε : ℝ) (hε : 0 < ε) :
    ∃ f : lp (fun _ : Equiv.Perm (Fin 3) ↦ ℝ) 2,
      (Function.support f).Finite ∧ (∀ x, 0 ≤ f x) ∧ ‖f‖ = 1 ∧
        ∀ g ∈ F, ‖leftTranslate 2 h2 g f - f‖ < ε := by
  exact (nonempty_leftInvariantMean_iff_reiterCondition _ 2 h2).mp
    (nonempty_leftInvariantMean_of_finite _) F ε hε

-- In particular, `(P_2)` holds on the whole group with `ε = 1 / 2`.
example (h2 : (2:ℝ≥0∞) < ∞) :
    ∃ f : lp (fun _ : Equiv.Perm (Fin 3) ↦ ℝ) 2,
      (Function.support f).Finite ∧ (∀ x, 0 ≤ f x) ∧ ‖f‖ = 1 ∧
        ∀ g ∈ Finset.univ, ‖leftTranslate 2 h2 g f - f‖ < 1 / 2 := by
  exact (nonempty_leftInvariantMean_iff_reiterCondition _ 2 h2).mp
    (nonempty_leftInvariantMean_of_finite _) Finset.univ (1 / 2) (by norm_num)

-- The forward direction at `p = 1`: `(P_1)` holds on the whole group with `ε = 1 / 2`.
example (h1 : (1:ℝ≥0∞) < ∞) :
    ∃ f : lp (fun _ : Equiv.Perm (Fin 3) ↦ ℝ) 1,
      (Function.support f).Finite ∧ (∀ x, 0 ≤ f x) ∧ ‖f‖ = 1 ∧
        ∀ g ∈ Finset.univ, ‖leftTranslate 1 h1 g f - f‖ < 1 / 2 := by
  exact (nonempty_leftInvariantMean_iff_reiterCondition _ 1 h1).mp
    (nonempty_leftInvariantMean_of_finite _) Finset.univ (1 / 2) (by norm_num)

-- Backward direction at `p = 1` with an explicit witness: the uniform function `1 / 6`
-- on S₃ is exactly invariant under translation, so `.mpr` yields a left-invariant mean.
example (h1 : (1:ℝ≥0∞) < ∞) :
    Nonempty (LeftInvariantMean (Equiv.Perm (Fin 3))) := by
  apply (nonempty_leftInvariantMean_iff_reiterCondition _ 1 h1).mpr
  intro F ε hε
  have hcard : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Fintype.card_perm, Fintype.card_fin]
    decide
  refine ⟨⟨fun _ ↦ (1 / 6 : ℝ), memℓp_gen ((hasSum_fintype _).summable)⟩,
    Set.finite_univ.subset (Set.subset_univ _), ?_, ?_, ?_⟩
  · intro x
    show (0 : ℝ) ≤ 1 / 6
    norm_num
  · have h1pos : (0 : ℝ) < (1 : ℝ≥0∞).toReal := by simp
    simp only [lp.norm_eq_tsum_rpow h1pos, ENNReal.toReal_one, div_one, Real.rpow_one]
    show (∑' _ : Equiv.Perm (Fin 3), ‖(1 / 6 : ℝ)‖) = 1
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, hcard, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6), nsmul_eq_mul]
    norm_num
  · intro g hg
    have hfix : ∀ m : Memℓp (fun _ : Equiv.Perm (Fin 3) ↦ (1 / 6 : ℝ)) 1,
        leftTranslate 1 h1 g (⟨fun _ ↦ (1 / 6 : ℝ), m⟩ : lp _ 1) =
          ⟨fun _ ↦ (1 / 6 : ℝ), m⟩ := by
      intro m
      ext x
      rfl
    rw [hfix, sub_self, norm_zero]
    exact hε

end MathlibExtTest.GroupTheory.ReiterCondition
