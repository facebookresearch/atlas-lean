/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.CompleteLift

open MetaMathlibExt.CompleteLift

-- Over a ring complete for the zero ideal, a homomorphism to `GL n (A ⧸ ⊥)` lifts.
example {A : Type} [CommRing A] [IsAdicComplete (⊥ : Ideal A) A] {H : Type} [Group H] [Fintype H]
    (hH : IsUnit ((Fintype.card H : ℕ) : A)) (n : Type) [Fintype n] [DecidableEq n]
    (ρ : H →* Matrix.GeneralLinearGroup n (A ⧸ (⊥ : Ideal A))) :
    ∃ ρ' : H →* Matrix.GeneralLinearGroup n A,
      (Matrix.GeneralLinearGroup.map (n := n) (Ideal.Quotient.mk ⊥)).comp ρ' = ρ :=
  exists_lift_of_isAdicComplete ⊥ hH ρ
