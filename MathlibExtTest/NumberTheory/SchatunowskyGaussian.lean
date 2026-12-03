/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SchatunowskyGaussian

/-! # Tests for Dalezman's Schatunowsky theorem for the Gaussian integers -/

namespace MathlibExtTest.SchatunowskyGaussian

open MetaMathlibExt

-- The three assertions of the theorem, in order.
example :
    let S : Set GaussianInt :=
      {α | ∀ β : GaussianInt, 1 < β.norm → β.norm < α.norm → IsCoprime α β → Prime β}
    (⟨5, 5⟩ : GaussianInt) ∈ S ∧ (∀ α ∈ S, α.norm ≤ 50) ∧
      ∀ α ∈ S, α.norm = 50 → Associated α ⟨5, 5⟩ :=
  gaussianInt_schatunowsky_max_norm_five_add_five_i

-- In particular no element of norm greater than fifty has the property.
example (α : GaussianInt) (h : 50 < α.norm) :
    ¬ ∀ β : GaussianInt, 1 < β.norm → β.norm < α.norm → IsCoprime α β → Prime β :=
  fun hα => absurd (gaussianInt_schatunowsky_max_norm_five_add_five_i.2.1 α hα) (not_le.2 h)

-- `7 + i` has norm `50` but not the property: `β = 3 - 4i = (2 - i) ^ 2` has norm `25`, is coprime
-- to `7 + i` (since `(2 + i) (7 + i) - 3 i β = 1`) and is not prime.
example : ¬ ∀ β : GaussianInt, 1 < β.norm → β.norm < (⟨7, 1⟩ : GaussianInt).norm →
    IsCoprime (⟨7, 1⟩ : GaussianInt) β → Prime β := by
  intro h
  have hβ : Prime (⟨3, -4⟩ : GaussianInt) :=
    h ⟨3, -4⟩ (by decide) (by decide) ⟨⟨2, 1⟩, ⟨0, -3⟩, by ext <;> simp⟩
  have hsq : (⟨3, -4⟩ : GaussianInt) = ⟨2, -1⟩ * ⟨2, -1⟩ := by ext <;> simp
  rcases hβ.irreducible.isUnit_or_isUnit hsq with hu | hu <;>
    exact absurd ((Zsqrtd.norm_eq_one_iff' (by norm_num) _).2 hu) (by decide)
