/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Valuation.ValuationRing

/-!
# Ring maps out of a valuation ring with a retraction and an embedding into the fraction field

Let `R` be a valuation ring with fraction field `K`, and `φ : R →+* A` a ring map with a left
inverse `ρ : A →+* R`. If `A` embeds into `K` compatibly with `φ`, then `φ` is bijective
(`ValuationRing.bijective_of_leftInverse_of_injective`).

This is how the global functions on a Weierstrass model over a discrete valuation ring are
identified with the base: they embed into the function field of the generic fibre, which is the
fraction field, and the identity section is a retraction.
-/

@[expose] public section

namespace ValuationRing

/-- **A ring map out of a valuation ring with a retraction and an embedding into the fraction
field is bijective.** Let `R` be a valuation ring with fraction field `K`, `φ : R →+* A` a ring
map with a left inverse `ρ : A →+* R`, and `ψ : A →+* K` an injective ring map with
`ψ ∘ φ = algebraMap R K`. Then `φ` is bijective. -/
theorem bijective_of_leftInverse_of_injective {R K A : Type*} [CommRing R] [IsDomain R]
    [ValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K] [CommRing A] (φ : R →+* A)
    (ρ : A →+* R) (hρ : Function.LeftInverse ρ φ) (ψ : A →+* K) (hψ : Function.Injective ψ)
    (hψφ : ψ.comp φ = algebraMap R K) : Function.Bijective φ := by
  have hψφ' : ∀ r, ψ (φ r) = algebraMap R K r := fun r => congrArg (· r) hψφ
  refine ⟨hρ.injective, fun a => ⟨ρ a, ?_⟩⟩
  -- `g := a - φ (ρ a)` lies in the kernel of `ρ`; it vanishes
  suffices H : ∀ g : A, ρ g = 0 → g = 0 by
    exact (sub_eq_zero.mp (H _ (by rw [map_sub, hρ (ρ a), sub_self]))).symm
  intro g hg
  rcases ValuationRing.isInteger_or_isInteger R (ψ g) with ⟨r, hr⟩ | ⟨b, hb⟩
  · -- `ψ g` lies in `R`: then `g = φ r`, and `r = ρ g = 0`
    have hgr : g = φ r := hψ (by rw [hψφ', hr])
    rw [hgr, hρ r] at hg
    rw [hgr, hg, map_zero]
  · -- `(ψ g)⁻¹ = b` lies in `R`: then `φ b * g = 1`, against `ρ g = 0`
    by_contra hg0
    have hψg : ψ g ≠ 0 := fun h => hg0 (hψ (by rw [h, map_zero]))
    have h1 : φ b * g = 1 := hψ (by rw [map_mul, hψφ', hb, inv_mul_cancel₀ hψg, map_one])
    have := congrArg ρ h1
    rw [map_mul, hg, mul_zero, map_one] at this
    exact zero_ne_one this

end ValuationRing
