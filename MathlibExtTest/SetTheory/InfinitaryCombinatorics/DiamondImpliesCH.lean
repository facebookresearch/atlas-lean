/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.SetTheory.InfinitaryCombinatorics.DiamondImpliesCH

open Cardinal Ordinal Set

namespace MetaMathlibExt

universe u

-- Cardinalities of the ordinal segment and its subsets, including the universe lift.
example : #(Iio (ω : Ordinal.{u})) = Cardinal.lift.{u + 1} (ℵ₀ : Cardinal.{u}) := by
  rw [cardinalMk_Iio, card_omega0]

example : #(Set (Iio (ω : Ordinal.{u}))) = (𝔠 : Cardinal.{u + 1}) := by
  rw [mk_set, cardinalMk_Iio, card_omega0, lift_aleph0, two_power_aleph0]

example : (ℵ₁ : Cardinal.{u + 1}) ≤ #(Set (Iio (ω : Ordinal.{u}))) := by
  rw [mk_set, cardinalMk_Iio, card_omega0, lift_aleph0, aleph_one_le_iff]
  exact cantor ℵ₀

-- A finite initial-segment check: {1, 3} is guessed at 4, and only 1 survives restriction to 2.
example : (Subtype.val : Iio (2 : ℕ) → ℕ) ⁻¹' ({1, 3} ∩ Iio (4 : ℕ)) = {⟨1, by decide⟩} := by
  ext x
  change ((x.val = 1 ∨ x.val = 3) ∧ x.val < 4) ↔ x = ⟨1, by decide⟩
  rw [Subtype.ext_iff]
  change ((x.val = 1 ∨ x.val = 3) ∧ x.val < 4) ↔ x.val = 1
  have hx : x.val < 2 := x.property
  omega

example (h : Diamond (ℵ₁ : Cardinal.{u})) : ContinuumHypothesis.{u} :=
  diamond_aleph_one_implies_continuumHypothesis h

end MetaMathlibExt
