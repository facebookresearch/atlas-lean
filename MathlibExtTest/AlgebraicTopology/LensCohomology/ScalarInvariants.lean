/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.LensCohomology.ScalarInvariants

open AlgebraicTopology.LensInvariants Polynomial TrivSqZeroExt

noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "K" => ZMod 7
local notation "H" => (⊤ : Subgroup Kˣ)

private lemma card_full : Nat.card H = 6 := by rw [Subgroup.card_top, Nat.card_units, Nat.card_zmod]

-- In degrees ten, eleven and twelve only the last two monomials are invariant.
example : inl (X ^ 5 : K[X]) ∉ fixed H ∧ inr (X ^ 5 : K[X]) ∈ fixed H ∧
    inl (X ^ 6 : K[X]) ∈ fixed H := by
  rw [(fixed_monomials H 5).1, (fixed_monomials H 5).2, (fixed_monomials H 6).1, card_full]
  decide

-- Recover the coefficient of the third odd monomial from degree thirty-five.
example (z : fixed H) : ((fixedEquiv H).symm z).snd.coeff 2 = z.val.snd.coeff 17 := by
  rw [fixedEquiv_symm_snd, card_full]

-- In the simultaneous action, the constant square-zero term does not have weight zero.
example (u : Kˣ) : (scale u (inl (C 2) + inr (1 + X) : DualNumber K[X])).snd.coeff 0 = u := by
  simp [scale_snd]

-- Under restriction from the full group to the subgroup of order two, the square-zero
-- coordinate picks up two powers of the smaller polynomial generator.
example (J : Subgroup Kˣ) (hJ : Nat.card J = 2) :
    (fixedEquiv H (DualNumber.eps : DualNumber K[X])).val =
      (fixedEquiv J (inr (X ^ 2 : K[X]))).val := by
  rw [restriction_formula (J := H) (show J ≤ H from le_top), card_full, hJ, generators_odd]

-- For the trivial action there is no shift, including in odd degree one.
example (v : DualNumber K[X]) : (fixedEquiv (⊥ : Subgroup Kˣ) v).val = v := by
  rw [fixedEquiv_apply, Subgroup.card_bot, generators_one]
