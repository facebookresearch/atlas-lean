/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Localization.Defs

/-!
# Ring maps out of a ring with a retraction and an embedding into a localization

Let `R` be a commutative ring, `S` a localization of `R` at a submonoid `M`, and `φ : R →+* A` a
ring map with a left inverse `ρ : A →+* R`. If `A` embeds into `S` compatibly with `φ`, then `φ`
is bijective (`IsLocalization.bijective_of_leftInverse_of_injective`).

For an element `g` of the kernel of `ρ`, write its image in `S` as `r / s` with `s ∈ M`. Then
`φ s * g = φ r`, so `r = ρ (φ s * g) = 0`, and `s` is a unit in `S`, so `g = 0`.

An application: the global functions on a Weierstrass model over a discrete valuation ring `R`
embed into the global functions on its generic fibre, which form the fraction field of `R`, and
the identity section gives the retraction; so they are identified with `R`.
-/

@[expose] public section

namespace IsLocalization

/-- **A ring map with a retraction and an embedding into a localization is bijective.** Let `R` be
a commutative ring, `M` a submonoid of `R` and `S` a localization of `R` at `M`. Let
`φ : R →+* A` be a ring map with a left inverse `ρ : A →+* R`, and `ψ : A →+* S` an injective ring
map with `ψ ∘ φ = algebraMap R S`. Then `φ` is bijective. -/
theorem bijective_of_leftInverse_of_injective {R S A : Type*} [CommRing R] (M : Submonoid R)
    [CommRing S] [Algebra R S] [IsLocalization M S] [CommRing A] (φ : R →+* A) (ρ : A →+* R)
    (hρ : Function.LeftInverse ρ φ) (ψ : A →+* S) (hψ : Function.Injective ψ)
    (hψφ : ψ.comp φ = algebraMap R S) : Function.Bijective φ := by
  have hψφ' : ∀ r, ψ (φ r) = algebraMap R S r := fun r => congrArg (· r) hψφ
  refine ⟨hρ.injective, fun a => ⟨ρ a, ?_⟩⟩
  -- `g := a - φ (ρ a)` lies in the kernel of `ρ`; it vanishes
  suffices H : ∀ g : A, ρ g = 0 → g = 0 by
    exact (sub_eq_zero.mp (H _ (by rw [map_sub, hρ (ρ a), sub_self]))).symm
  intro g hg
  -- write `ψ g = r / s` with `s ∈ M`
  obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj M (ψ g)
  simp only at hrs
  -- `φ s * g = φ r`, so `r = ρ (φ s * g) = 0`
  have h1 : φ s * g = φ r := hψ (by rw [map_mul, hψφ', mul_comm, hrs, hψφ'])
  have hr : r = 0 := by
    have := congrArg ρ h1
    rw [map_mul, hg, mul_zero, hρ r] at this
    exact this.symm
  -- `ψ (φ s) = algebraMap R S s` is a unit, so `ψ g = 0`
  have h2 : ψ g * algebraMap R S s = 0 := by rw [hrs, hr, map_zero]
  have hu : IsUnit (algebraMap R S s) := IsLocalization.map_units S s
  have h3 : ψ g = 0 := by
    have := congrArg (· * (hu.unit⁻¹ : Sˣ).val) h2
    simpa [mul_assoc] using this
  exact hψ (by rw [h3, map_zero])

end IsLocalization
