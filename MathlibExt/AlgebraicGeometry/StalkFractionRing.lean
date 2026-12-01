/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Properties

/-!
# The stalk at the generic point of an irreducible component

* `AlgebraicGeometry.isFractionRing_stalk_of_closure_mem_irreducibleComponents`: let `η` be a
  point of a scheme `X` whose stalk is a domain, and `ξ` the generic point of an irreducible
  component of `X` through `η`. Then the stalk at `ξ` is the fraction field of the stalk at `η`,
  through the specialization map.

On an affine open `U ∋ η`, the prime of `ξ` is a minimal prime of `Γ(X, U)` contained in that of
`η`, so it is the kernel of `Γ(X, U) → 𝒪_{X,η}`, and `𝒪_{X,ξ}` is the localization of `𝒪_{X,η}` at
its nonzero elements. Mathlib has the integral case, `IsFractionRing (X.presheaf.stalk x)
X.functionField` for integral `X`.
-/

@[expose] public section

namespace AlgebraicGeometry

open CategoryTheory

universe u

variable {X : Scheme.{u}}

/-- Let `η` be a point of a scheme `X` whose stalk is a domain, and `ξ` the generic point of an
irreducible component of `X` through `η` (so `ξ ⤳ η`). Then the stalk at `ξ` is the fraction
field of the stalk at `η`, through the specialization map `𝒪_{X,η} → 𝒪_{X,ξ}`. -/
theorem isFractionRing_stalk_of_closure_mem_irreducibleComponents {ξ η : X} (h : ξ ⤳ η)
    (hξ : closure {ξ} ∈ irreducibleComponents X) [IsDomain (X.presheaf.stalk η)] :
    letI := (X.presheaf.stalkSpecializes h).hom.toAlgebra
    IsFractionRing (X.presheaf.stalk η) (X.presheaf.stalk ξ) := by
  let _ := (X.presheaf.stalkSpecializes h).hom.toAlgebra
  -- `ξ` has no proper generization
  have hmin : ∀ y, y ⤳ ξ → y = ξ := fun y hy ↦ by
    have hsub := specializes_iff_closure_subset.mp hy
    have := hξ.2 isIrreducible_singleton.closure hsub
    exact (Inseparable.eq (inseparable_iff_closure_eq.mpr (hsub.antisymm this).symm))
  obtain ⟨_, ⟨U, hU, rfl⟩, hηU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ η) isOpen_univ
  have hU : IsAffineOpen U := hU
  have hξU : ξ ∈ U := h.mem_open U.isOpen hηU
  let x : U := ⟨η, hηU⟩
  let y : U := ⟨ξ, hξU⟩
  let _ := X.presheaf.algebra_section_stalk x
  let _ := X.presheaf.algebra_section_stalk y
  have := hU.isLocalization_stalk x
  have := hU.isLocalization_stalk y
  set q := (hU.primeIdealOf x).asIdeal
  set p := (hU.primeIdealOf y).asIdeal
  have : IsScalarTower Γ(X, U) (X.presheaf.stalk η) (X.presheaf.stalk ξ) :=
    IsScalarTower.of_algebraMap_eq fun b ↦ by
      change (X.presheaf.germ U ξ hξU).hom b =
        (X.presheaf.germ U η hηU ≫ X.presheaf.stalkSpecializes h).hom b
      rw [TopCat.Presheaf.germ_stalkSpecializes]
  have hind := hU.fromSpec.isOpenEmbedding.isInducing
  have e1 : hU.fromSpec (hU.primeIdealOf y) = ξ := hU.fromSpec_primeIdealOf y
  have e2 : hU.fromSpec (hU.primeIdealOf x) = η := hU.fromSpec_primeIdealOf x
  have hpq : p ≤ q := (PrimeSpectrum.le_iff_specializes _ _).mpr
    (hind.specializes_iff.mp (by rw [e1, e2]; exact h))
  -- `p` is a minimal prime of `Γ(X, U)`
  have hpmin : ∀ P : Ideal Γ(X, U), P.IsPrime → P ≤ p → p ≤ P := fun P hP hPp ↦ by
    let P' : Spec Γ(X, U) := ⟨P, hP⟩
    have hsp : hU.fromSpec P' ⤳ ξ := by
      have := hind.specializes_iff.mpr
        ((PrimeSpectrum.le_iff_specializes P' (hU.primeIdealOf y)).mp hPp)
      rwa [e1] at this
    have := hind.injective ((hmin _ hsp).trans e1.symm)
    exact (congrArg PrimeSpectrum.asIdeal this).ge
  -- the kernel of `Γ(X, U) → 𝒪_{X,η}` is `p`
  have hker : ∀ b : Γ(X, U), algebraMap Γ(X, U) (X.presheaf.stalk η) b = 0 ↔ b ∈ p := by
    have hkp : RingHom.ker (algebraMap Γ(X, U) (X.presheaf.stalk η)) ≤ p := fun b hb ↦ by
      obtain ⟨⟨t, ht⟩, htb⟩ := (IsLocalization.map_eq_zero_iff q.primeCompl _ b).mp hb
      exact ((inferInstance : p.IsPrime).mem_or_mem (htb ▸ p.zero_mem)).resolve_left
        (fun htp ↦ ht (hpq htp))
    have hpk := hpmin _ (RingHom.ker_isPrime _) hkp
    exact fun b ↦ ⟨fun hb ↦ hkp hb, fun hb ↦ hpk hb⟩
  have hloc := IsLocalization.isLocalization_of_submonoid_le (X.presheaf.stalk η)
    (X.presheaf.stalk ξ) q.primeCompl p.primeCompl (fun t ht htp ↦ ht (hpq htp))
  refine IsLocalization.of_le
    (M := Submonoid.map (algebraMap Γ(X, U) (X.presheaf.stalk η)) p.primeCompl)
    (S := X.presheaf.stalk ξ) (nonZeroDivisors (X.presheaf.stalk η)) ?_ ?_
  · rintro _ ⟨s, hs, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero fun h0 ↦ hs ((hker s).mp h0)
  · intro z hz
    obtain ⟨⟨b, t, ht⟩, hzt⟩ := IsLocalization.surj q.primeCompl z
    have hb : b ∉ p := fun hb ↦ by
      rw [(hker b).mpr hb] at hzt
      exact nonZeroDivisors.coe_ne_zero ⟨_, mem_nonZeroDivisors_of_ne_zero
        fun h0 ↦ ht (hpq ((hker t).mp h0))⟩ ((mul_eq_zero.mp hzt).resolve_left
          (nonZeroDivisors.coe_ne_zero ⟨z, mem_nonZeroDivisors_of_ne_zero
            (nonZeroDivisors.coe_ne_zero ⟨z, hz⟩)⟩))
    have hz' := congrArg (algebraMap (X.presheaf.stalk η) (X.presheaf.stalk ξ)) hzt
    rw [map_mul, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply] at hz'
    have hbu := IsLocalization.map_units (X.presheaf.stalk ξ) (⟨b, hb⟩ : p.primeCompl)
    rw [← hz'] at hbu
    exact isUnit_of_mul_isUnit_left hbu

end AlgebraicGeometry
