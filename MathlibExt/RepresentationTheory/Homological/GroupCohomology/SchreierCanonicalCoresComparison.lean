/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.SchreierCoresComparison
public import
  MathlibExt.RepresentationTheory.Homological.GroupCohomology.SchreierTransferArbitraryIndependence

/-!
# Canonical degree-two transfer and the explicit Cores API

Canonical all-degree Schreier corestriction agrees in degree two with `Cores.cores` for every
left-coset section. This identifies the existing APIs and transports coefficient naturality
and the index-multiple restriction law, without introducing another transfer construction.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open CategoryTheory

namespace groupCohomology

universe u
variable {k G : Type u} [CommRing k] [Group G] {H : Subgroup G} [H.FiniteIndex]

/-- The canonical all-degree transfer agrees in degree two with the explicit Cores map. -/
theorem schreierCorestriction_two_eq_cores (A : Rep k G) (τ : Cores.Transversal H) :
    (schreierCorestriction H A 2).hom = Cores.cores A τ := by
  calc
    _ = (corestrictionOfRightTransversal A τ.toRightTransversal 2).hom :=
      congrArg ModuleCat.Hom.hom
        (schreierCorestriction_eq_of_rightTransversal H A τ.toRightTransversal 2)
    _ = corestrictionH2OfRightTransversal A τ.toRightTransversal :=
      corestrictionOfRightTransversal_two_eq A τ.toRightTransversal
    _ = Cores.cores A τ := corestrictionH2OfRightTransversal_eq_cores A τ.toRightTransversal τ

/-- Coefficient morphisms commute with the explicit Cores transfer on H². -/
theorem Cores.cores_naturality_of_schreier
    {A B : Rep k G} (φ : A ⟶ B) (τ : Cores.Transversal H) :
    (map (MonoidHom.id G) φ 2).hom.comp (Cores.cores A τ) =
      (Cores.cores B τ).comp
        (map (MonoidHom.id H) ((Rep.resFunctor H.subtype).map φ) 2).hom := by
  have hn := congrArg ModuleCat.Hom.hom (schreierCorestriction_naturality H φ 2)
  simp only [ModuleCat.hom_comp] at hn
  rw [schreierCorestriction_two_eq_cores A τ, schreierCorestriction_two_eq_cores B τ] at hn
  exact hn

/-- Restriction followed by the explicit Cores map is multiplication by subgroup index. -/
theorem Cores.cores_restriction_of_schreier (A : Rep k G) (τ : Cores.Transversal H) :
    (Cores.cores A τ).comp (map H.subtype (𝟙 (Rep.res H.subtype A)) 2).hom =
      H.index • LinearMap.id := by
  have hi := congrArg ModuleCat.Hom.hom (schreierCorestriction_restriction H A 2)
  simp only [ModuleCat.hom_comp, ModuleCat.hom_nsmul, ModuleCat.hom_id] at hi
  rw [schreierCorestriction_two_eq_cores A τ] at hi
  exact hi

end groupCohomology
