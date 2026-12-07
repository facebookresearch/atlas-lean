/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.SquareZeroLift
public import Mathlib.Algebra.Order.Field.Rat

open MetaMathlibExt.SquareZeroLift

-- Over `ℚ`, whose zero ideal is square-zero, a homomorphism from a finite group to
-- `GL n (ℚ ⧸ ⊥)` lifts.
example {H : Type} [Group H] [Finite H] (n : Type) [Fintype n] [DecidableEq n]
    (ρ : H →* Matrix.GeneralLinearGroup n (ℚ ⧸ (⊥ : Ideal ℚ))) :
    ∃ ρ' : H →* Matrix.GeneralLinearGroup n ℚ,
      (Matrix.GeneralLinearGroup.map (n := n) (Ideal.Quotient.mk ⊥)).comp ρ' = ρ :=
  exists_lift_of_sq_eq_bot (by simp) (IsUnit.mk0 _ (by exact_mod_cast Nat.card_pos.ne')) ρ
