/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Polynomial.DifferentiationNorm

open Polynomial PolynomialDifferentiation Set

-- The chosen norm is definite, and measures a negative constant by its absolute value.
example : ∃ q : Seminorm ℝ ℝ[X], q (C (-3)) = 3 ∧ ∀ p, q p = 0 ↔ p = 0 := by
  obtain ⟨q, hq, hz⟩ := exists_coefficient_norm
  exact ⟨q, by rw [hq, supNorm_C]; norm_num [Real.norm_eq_abs], hz⟩

-- The sharp second-derivative bound in degree four is attained, not just approached.
example : IsGreatest {y : ℝ | ∃ p : ℝ[X], p.natDegree ≤ 4 ∧ p.supNorm ≤ 1 ∧
    (derivative^[2] p).supNorm = y} 12 := by
  simpa [Nat.descFactorial] using (isGreatest_derivative_unitBall 4 2).1

-- Differentiating more often than the degree annihilates every polynomial in the unit ball.
example (p : ℝ[X]) (hn : p.natDegree ≤ 2) (hb : p.supNorm ≤ 1) :
    (derivative^[3] p).supNorm = 0 := by
  apply le_antisymm _ (supNorm_nonneg _)
  simpa [Nat.descFactorial] using (isGreatest_derivative_unitBall 2 3).1.2
    (show (derivative^[3] p).supNorm ∈ {y : ℝ | ∃ q : ℝ[X], q.natDegree ≤ 2 ∧ q.supNorm ≤ 1 ∧
      (derivative^[3] q).supNorm = y} from ⟨p, hn, hb, rfl⟩)

-- Even on the unit sphere, differentiation exceeds a given finite threshold.
example : ∃ p : ℝ[X], p.supNorm = 1 ∧ 1000 < p.derivative.supNorm := by
  obtain ⟨v, ⟨p, hp, rfl⟩, hv⟩ := not_bddAbove_iff.mp not_bddAbove_derivative_unitSphere 1000
  exact ⟨p, hp, hv⟩
