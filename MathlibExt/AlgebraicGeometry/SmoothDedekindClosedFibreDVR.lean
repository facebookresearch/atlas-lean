/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SmoothSpecialFibreDVR
public import MathlibExt.RingTheory.RegularLocalRing.SmoothDedekindClosedFibre

/-!
# Local rings of smooth schemes over a Dedekind base at generic points of closed fibres

Let `R` be a Dedekind domain and `f : X ⟶ Spec R` a smooth morphism.

* `AlgebraicGeometry.isDiscreteValuationRing_stalk_of_smooth_of_generic_closedFiber`: for a point
  `η` over a closed point `s ≠ (0)` that is a generic point of the fibre over `s`, the local ring of
  `X` at `η` is a discrete valuation ring
  (`Algebra.Smooth.isDiscreteValuationRing_localization_of_isDedekindDomain` on an affine open);
* `AlgebraicGeometry.isFractionRing_stalk_of_mem_irreducibleComponents`: in any scheme, if the
  local ring at `η` is a domain and `ξ` is the generic point of an irreducible component through
  `η`, the local ring at `ξ` is the fraction field of the local ring at `η`;
* both together, for a smooth scheme over a Dedekind domain, in `AlgebraicGeometry`:
  `isDiscreteValuationRing_and_isFractionRing_stalk_of_smooth_of_generic_closedFiber`.

Reference: S. Lichtenstein, "Néron models", Stanford seminar notes, 2011, proof 2.2.6 of
Proposition 2.2.4, p. 9.
-/

@[expose] public section

open IsLocalRing

namespace AlgebraicGeometry

open CategoryTheory

universe u

variable {X : Scheme.{u}} {R : CommRingCat.{u}} [IsDedekindDomain R] (f : X ⟶ Spec R) [Smooth f]

/-- **The local ring of a smooth scheme over a Dedekind domain at a generic point of a closed fibre
is a DVR.** Let `f : X ⟶ Spec R` be smooth over a Dedekind domain `R`, and `η` a point of `X`
whose image `f η` is a closed point with nonzero prime ideal, and which is a generic point of the
fibre over `f η`: no other point of that fibre specializes to `η`. Then the stalk of `X` at `η` is a
discrete valuation ring. -/
theorem isDiscreteValuationRing_stalk_of_smooth_of_generic_closedFiber {η : X}
    (hmax : (f η).asIdeal.IsMaximal) (hne : (f η).asIdeal ≠ ⊥)
    (hgen : ∀ y, y ⤳ η → f y = f η → y = η) :
    haveI := isDomain_stalk_of_smooth f η
    IsDiscreteValuationRing (X.presheaf.stalk η) := by
  have := isDomain_stalk_of_smooth f η
  obtain ⟨_, ⟨U, hU, rfl⟩, hηU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ η) isOpen_univ
  have hU : IsAffineOpen U := hU
  let φB : R ⟶ Γ(X, U) := (Scheme.ΓSpecIso R).inv ≫ f.appLE ⊤ U le_top
  let _ : Algebra R Γ(X, U) := φB.hom.toAlgebra
  have : Algebra.Smooth R Γ(X, U) := RingHom.Smooth.comp
    (RingHom.Smooth.of_bijective (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).inv))
    (f.smooth_appLE (isAffineOpen_top (Spec R)) hU le_top)
  let x' : U := ⟨η, hηU⟩
  set q := (hU.primeIdealOf x').asIdeal with hq_def
  have hfrom : hU.fromSpec (hU.primeIdealOf x') = η := hU.fromSpec_primeIdealOf x'
  have hcomap : (f η).asIdeal = q.comap (algebraMap R Γ(X, U)) :=
    congrArg PrimeSpectrum.asIdeal (hfrom ▸ apply_fromSpec_eq_comap f hU (hU.primeIdealOf x'))
  have hq : q ∈ (Ideal.map (algebraMap R Γ(X, U)) (f η).asIdeal).minimalPrimes := by
    refine ⟨⟨inferInstance, Ideal.map_le_iff_le_comap.mpr hcomap.le⟩, fun p hp hpq ↦ ?_⟩
    have := hp.1
    let P : Spec Γ(X, U) := ⟨p, hp.1⟩
    have hsp : hU.fromSpec P ⤳ η := hfrom ▸
      ((PrimeSpectrum.le_iff_specializes P (hU.primeIdealOf x')).mp hpq).map
        hU.fromSpec.continuous
    have hfP : f (hU.fromSpec P) = f η := by
      rw [apply_fromSpec_eq_comap f hU P]
      refine PrimeSpectrum.ext (le_antisymm ?_ (Ideal.map_le_iff_le_comap.mp hp.2))
      exact hcomap ▸ Ideal.comap_mono hpq
    have hPη := hgen _ hsp hfP
    rw [← hfrom] at hPη
    have := hU.fromSpec.isOpenEmbedding.injective hPη
    exact (congrArg PrimeSpectrum.asIdeal this).ge
  let _ := X.presheaf.algebra_section_stalk x'
  have := hU.isLocalization_stalk x'
  exact Algebra.Smooth.isDiscreteValuationRing_localization_of_isDedekindDomain hne hq
    (X.presheaf.stalk η)

omit [IsDedekindDomain R] in
/-- Let `η` be a point of a scheme `X` whose stalk is a domain, and `ξ` the generic point of an
irreducible component of `X` through `η` (so `ξ ⤳ η`). Then the stalk at `ξ` is the fraction
field of the stalk at `η`, through the specialization map `𝒪_{X,η} → 𝒪_{X,ξ}`. -/
theorem isFractionRing_stalk_of_mem_irreducibleComponents {ξ η : X} (h : ξ ⤳ η)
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

/-- **Local rings at generic points of closed fibres.** Let `f : X ⟶ Spec R` be smooth over a
Dedekind domain `R`, and `η` a point of `X` whose image `f η` is a closed point with nonzero prime
ideal, and which is a generic point of the fibre over `f η`. Then the stalk of `X` at `η` is a
discrete valuation ring, and its fraction field is the stalk at the generic point `ξ` of the
irreducible component of `X` through `η`, that is the function field of that component. -/
theorem isDiscreteValuationRing_and_isFractionRing_stalk_of_smooth_of_generic_closedFiber
    {η : X}
    (hmax : (f η).asIdeal.IsMaximal) (hne : (f η).asIdeal ≠ ⊥)
    (hgen : ∀ y, y ⤳ η → f y = f η → y = η) :
    haveI := isDomain_stalk_of_smooth f η
    IsDiscreteValuationRing (X.presheaf.stalk η) ∧
      ∀ ξ (h : ξ ⤳ η), closure {ξ} ∈ irreducibleComponents X →
        letI := (X.presheaf.stalkSpecializes h).hom.toAlgebra
        IsFractionRing (X.presheaf.stalk η) (X.presheaf.stalk ξ) :=
  have := isDomain_stalk_of_smooth f η
  ⟨isDiscreteValuationRing_stalk_of_smooth_of_generic_closedFiber f hmax hne hgen,
    fun _ h hξ ↦ isFractionRing_stalk_of_mem_irreducibleComponents h hξ⟩

end AlgebraicGeometry
