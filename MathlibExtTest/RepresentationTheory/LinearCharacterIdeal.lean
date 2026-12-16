/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RepresentationTheory.LinearCharacterIdeal

namespace MathlibExtTest.RepresentationTheory.LinearCharacterIdeal

open MonoidAlgebra MathlibExt.RepresentationTheory.LinearCharacterIdeal

variable {G : Type*} [Group G]

/-- The coefficient of `e_χ` at `s ∈ K` is `χ(s)⁻¹ / |K|`: this pins both the inverse of the
character value and the normalization by `|K|`. -/
example (K : Subgroup G) [Fintype K] (χ : K →* ℂˣ) (s : K) :
    (linearCharIdempotent K χ).coeff (s : G) =
      (Fintype.card K : ℂ)⁻¹ * (((χ s)⁻¹ : ℂˣ) : ℂ) := by
  classical
  unfold linearCharIdempotent
  rw [coeff_smul_apply, coeff_sum, Finset.sum_apply', smul_eq_mul]
  congr 1
  rw [Finset.sum_eq_single s]
  · simp [coeff_single]
  · intro t _ hts
    simp [coeff_single, Subtype.coe_injective.ne hts]
  · simp

/-- `e_χ` has no coefficient outside `K`. -/
example (K : Subgroup G) [Fintype K] (χ : K →* ℂˣ) (g : G) (hg : g ∉ K) :
    (linearCharIdempotent K χ).coeff g = 0 := by
  classical
  unfold linearCharIdempotent
  rw [coeff_smul_apply, coeff_sum, Finset.sum_apply', smul_eq_mul]
  rw [Finset.sum_eq_zero, mul_zero]
  intro t _
  have : (t : G) ≠ g := fun h => hg (h ▸ t.2)
  simp [coeff_single, this]

/-- On the left ideal, `g` acts by left multiplication by its basis vector. -/
example (e a : MonoidAlgebra ℂ G) (g : G) :
    ((leftIdealRep e g ⟨a * e, a, rfl⟩ : leftIdeal e) : MonoidAlgebra ℂ G) =
      single g (1 : ℂ) * (a * e) :=
  leftIdealRep_apply_coe e g _

/-- The left-ideal API needs only a monoid: here the multiplicative monoid `ℕ`, which is not a
group. -/
example (e : MonoidAlgebra ℂ ℕ) (x : leftIdeal e) :
    ((leftIdealRep e 2 x : leftIdeal e) : MonoidAlgebra ℂ ℕ) =
      single (2 : ℕ) (1 : ℂ) * (x : MonoidAlgebra ℂ ℕ) :=
  leftIdealRep_apply_coe e 2 x

end MathlibExtTest.RepresentationTheory.LinearCharacterIdeal
