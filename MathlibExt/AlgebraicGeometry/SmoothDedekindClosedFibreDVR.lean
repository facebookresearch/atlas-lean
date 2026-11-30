/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SmoothSpecialFibreDVR
public import MathlibExt.AlgebraicGeometry.StalkFractionRing
public import MathlibExt.RingTheory.RegularLocalRing.SmoothDedekindClosedFibre

/-!
# Local rings of smooth schemes over a Dedekind base at generic points of closed fibres

Let `R` be a Dedekind domain and `f : X ⟶ Spec R` a smooth morphism.

* `AlgebraicGeometry.isDiscreteValuationRing_stalk_of_smooth_of_generic_closedFiber`: for a point
  `η` over a nonzero prime `s` of `R` (a closed point other than the generic point) that is a
  generic point of the fibre over `s`, the local ring of `X` at `η` is a discrete valuation ring
  (`Algebra.Smooth.isDiscreteValuationRing_localization_of_isDedekindDomain` on an affine open,
  through `AlgebraicGeometry.primeIdealOf_mem_minimalPrimes_map`);
* with `AlgebraicGeometry.isFractionRing_stalk_of_closure_mem_irreducibleComponents`, its fraction
  field is the local ring at the generic point of the irreducible component through `η`; both
  together in `AlgebraicGeometry`:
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
whose image `f η` is a nonzero prime (a closed point other than the generic point), and which is a
generic point of the fibre over `f η`: no other point of that fibre specializes to `η`. Then the
stalk of `X` at `η` is a discrete valuation ring. -/
theorem isDiscreteValuationRing_stalk_of_smooth_of_generic_closedFiber {η : X}
    (hne : (f η).asIdeal ≠ ⊥) (hgen : ∀ y, y ⤳ η → f y = f η → y = η) :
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
  have hq : (hU.primeIdealOf x').asIdeal ∈
      (Ideal.map (algebraMap R Γ(X, U)) (f η).asIdeal).minimalPrimes :=
    primeIdealOf_mem_minimalPrimes_map f hU hηU hgen
  let _ := X.presheaf.algebra_section_stalk x'
  have := hU.isLocalization_stalk x'
  have := (f η).isPrime
  exact Algebra.Smooth.isDiscreteValuationRing_localization_of_isDedekindDomain hne hq
    (X.presheaf.stalk η)

/-- **Local rings at generic points of closed fibres.** Let `f : X ⟶ Spec R` be smooth over a
Dedekind domain `R`, and `η` a point of `X` whose image `f η` is a nonzero prime (a closed point
other than the generic point), and which is a generic point of the fibre over `f η`. Then the
stalk of `X` at `η` is a discrete valuation ring, and its fraction field is the stalk at the generic
point `ξ` of the irreducible component of `X` through `η`, that is the function field of that
component. -/
theorem isDiscreteValuationRing_and_isFractionRing_stalk_of_smooth_of_generic_closedFiber
    {η : X} (hne : (f η).asIdeal ≠ ⊥) (hgen : ∀ y, y ⤳ η → f y = f η → y = η) :
    haveI := isDomain_stalk_of_smooth f η
    IsDiscreteValuationRing (X.presheaf.stalk η) ∧
      ∀ ξ (h : ξ ⤳ η), closure {ξ} ∈ irreducibleComponents X →
        letI := (X.presheaf.stalkSpecializes h).hom.toAlgebra
        IsFractionRing (X.presheaf.stalk η) (X.presheaf.stalk ξ) :=
  have := isDomain_stalk_of_smooth f η
  ⟨isDiscreteValuationRing_stalk_of_smooth_of_generic_closedFiber f hne hgen,
    fun _ h hξ ↦ isFractionRing_stalk_of_closure_mem_irreducibleComponents h hξ⟩

end AlgebraicGeometry
