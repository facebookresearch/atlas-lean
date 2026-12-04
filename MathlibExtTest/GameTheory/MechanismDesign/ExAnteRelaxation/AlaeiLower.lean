/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.AlaeiLower
import Mathlib.Tactic.NormNum

open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation

-- Sharpness is quantified over finite feasible instances, not a bidder at infinity.
example : IsLeast {c | IsTriangularAPBound c} alaeiRho := isLeast_alaeiRho
example : ∃ (n : ℕ) (v q : Fin n → ℝ), (∀ i, 0 ≤ v i) ∧ (∀ i, 0 ≤ q i) ∧ ∑ i, q i ≤ 1 ∧
    (∀ p, 0 < p → triPriceRev v q p ≤ 1) ∧ alaeiRho - 1 / 100 ≤ ∑ i, v i * q i :=
  exists_feasible_ge (by norm_num)
example {c : ℝ} (h : c < alaeiRho) : ¬ IsTriangularAPBound c :=
  fun hc => (not_le.2 h) (alaeiRho_le_of_isTriangularAPBound hc)
