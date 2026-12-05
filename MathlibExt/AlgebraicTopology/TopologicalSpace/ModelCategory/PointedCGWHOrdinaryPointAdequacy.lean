/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.TopologicalSpace.ModelCategory.PointedCGWHDerivedHomTransport
public import MathlibExt.AlgebraicTopology.ModelCategory.DerivedTensorSourceProjection
public import MathlibExt.AlgebraicTopology.ModelCategory.EnrichedLocalizedPointRepresentation

/-!
# Ordinary points of the pointed CGWH derived self-enrichment

The point-representation criterion is applied to the pointed homotopy category of
`PointedCGWH = Under CGWH.point`, with its actual cofibrant replacement and identity fibrant
replacement, the derived smash product as monoidal structure and `S⁰` as unit:

* the localized adjunction is the derived smash/based-Hom adjunction
  `(tensor q).obj X ⊣ (derivedInternalHom q r).obj (op X)`;
* the right comparison is the transport `derivedHomTransport q r` from the derived based mapping
  object to the derived self-enriched Hom.

The adjunct of the chosen enriched unit of `X` is the derived right unitor of `X`; in original
coordinates the right unitor has the literal Q/R unit word. Hence the representing arrow is an
isomorphism, every ordinary point map of the derived self-enrichment is bijective, and the
ordinary point of a morphism is its transported `S⁰`-Hom equivalence.

Source: Kelly, *Basic Concepts of Enriched Category Theory*, Sections 1.3 and 1.6; Hovey,
*Model Categories*, Theorem 4.3.2.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits MorphismProperty HomotopicalAlgebra Opposite
open MonoidalCategory
open scoped MonoidalCategory MonoidalClosed CGWH.modelCategory

namespace PointedCGWH

open DerivedTensorSource ChosenEnrichedHomLocalization ChosenDerivedEnrichedComposition
open EnrichedReplacementChoiceNaturality

local notation "π" => MorphismProperty.Q (weakEquivalences PointedCGWH)
local notation "Ho" => MorphismProperty.Localization (weakEquivalences PointedCGWH)

/-- The derived smash product of the pointed homotopy category. -/
@[instance_reducible]
def derivedSmashMonoidal : MonoidalCategory (Ho) :=
  MonoidalHo.monoidalCategory cofibrantReplacement.{u, v}

attribute [local instance] derivedSmashMonoidal

/-- The projection to the pointed homotopy category is lax monoidal for the derived smash
product, with identity unit comparison. -/
@[instance_reducible]
def derivedProjectionLaxMonoidal :
    (MorphismProperty.Q (weakEquivalences PointedCGWH.{u, v})).LaxMonoidal :=
  MonoidalHo.projectionLaxMonoidal cofibrantReplacement.{u, v}

attribute [local instance] derivedProjectionLaxMonoidal

/-- The unit of the derived smash product is the projected `S⁰`. -/
theorem derivedSmash_unit : (𝟙_ (Ho) : Ho) = (π).obj (𝟙_ PointedCGWH.{u, v}) := rfl

/-- The derived smash/based-Hom adjunction at `X`. -/
abbrev derivedSmashHomAdjunction (X : Ho) :
    (tensor cofibrantReplacement.{u, v}).obj X ⊣
      (derivedInternalHom cofibrantReplacement fibrantReplacement).obj (op X) :=
  DerivedTensorSourceAdjunction.adjunction cofibrantReplacement fibrantReplacement X

/-- The transport at `X`, as the right comparison of the point representation. -/
abbrev derivedHomTransportAt (X : Ho) :
    (derivedInternalHom cofibrantReplacement.{u, v} fibrantReplacement).obj (op X) ≅
      (derived (V := PointedCGWH.{u, v}) cofibrantReplacement fibrantReplacement
        selfHomClassCompatibility).obj (op X) :=
  (derivedHomTransport cofibrantReplacement fibrantReplacement).app (op X)

/-- The point representation applied to `ρ_X ≫ f` is the transported `S⁰`-Hom equivalence. -/
theorem localizedPointHomEquiv_rightUnitor (X Y : Ho) (f : X ⟶ Y) :
    localizedPointHomEquiv cofibrantReplacement.{u, v} fibrantReplacement selfHomClassCompatibility
        X (derivedSmashHomAdjunction X) (derivedHomTransportAt X) Y
        ((derivedRightUnitor cofibrantReplacement).hom.app X ≫ f) =
      sphereZeroHomEquiv cofibrantReplacement fibrantReplacement X Y f ≫
        ((derivedHomTransport cofibrantReplacement fibrantReplacement).hom.app (op X)).app Y := by
  change (derivedSmashHomAdjunction X).homEquiv _ Y
      ((derivedRightUnitor cofibrantReplacement).hom.app X ≫ f) ≫
    ((derivedHomTransport cofibrantReplacement fibrantReplacement).hom.app (op X)).app Y = _
  rw [DerivedTensorSourceAdjunction.adjunction_homEquiv, sphereZeroHomEquiv_apply]

/-- At an original pointed space, the transported `S⁰`-Hom equivalence of the identity is the
chosen enriched unit. -/
theorem sphereZeroHomEquiv_id_transport (X₀ : PointedCGWH.{u, v}) :
    sphereZeroHomEquiv cofibrantReplacement fibrantReplacement ((π).obj X₀) ((π).obj X₀) (𝟙 _) ≫
        ((derivedHomTransport cofibrantReplacement fibrantReplacement).hom.app
          (op ((π).obj X₀))).app ((π).obj X₀) =
      @eId (Ho) _ _ (Ho)
        (enrichment cofibrantReplacement fibrantReplacement selfHomClassCompatibility)
        ((π).obj X₀) := by
  rw [← (π).map_id, sphereZeroHomEquiv_transport, MonoidalClosed.curry'_id,
    ← originalToDerived_map_id cofibrantReplacement fibrantReplacement selfHomClassCompatibility
      X₀]
  change _ = 𝟙 _ ≫ _
  rw [Category.id_comp]
  rfl

/-- The adjunct of the chosen enriched unit is the derived right unitor. -/
theorem unitAdjoint_eq_rightUnitor (X : Ho) :
    ordinaryPointUnitAdjoint cofibrantReplacement.{u, v} fibrantReplacement
        selfHomClassCompatibility X (derivedSmashHomAdjunction X) (derivedHomTransportAt X) =
      (derivedRightUnitor cofibrantReplacement).hom.app X := by
  obtain ⟨X₀, rfl⟩ :=
    (Localization.Construction.objEquiv (weakEquivalences PointedCGWH.{u, v})).surjective X
  change ordinaryPointUnitAdjoint cofibrantReplacement fibrantReplacement
      selfHomClassCompatibility ((π).obj X₀) (derivedSmashHomAdjunction _)
      (derivedHomTransportAt _) = (derivedRightUnitor cofibrantReplacement).hom.app ((π).obj X₀)
  symm
  apply (localizedPointHomEquiv cofibrantReplacement fibrantReplacement selfHomClassCompatibility
    ((π).obj X₀) (derivedSmashHomAdjunction _) (derivedHomTransportAt _) ((π).obj X₀)).injective
  rw [ordinaryPointUnitAdjoint, Equiv.apply_symm_apply, ← Category.comp_id
    ((derivedRightUnitor cofibrantReplacement).hom.app ((π).obj X₀)),
    localizedPointHomEquiv_rightUnitor]
  exact sphereZeroHomEquiv_id_transport X₀

/-- In original coordinates, the derived right unitor of an original pointed space has the
literal original Q/R unit word. -/
theorem rightUnitor_unitWord (X₀ : PointedCGWH.{u, v}) :
    localizedPointHomEquiv cofibrantReplacement.{u, v} fibrantReplacement selfHomClassCompatibility
          ((π).obj X₀) (derivedSmashHomAdjunction _) (derivedHomTransportAt _) ((π).obj X₀)
          ((derivedRightUnitor cofibrantReplacement).hom.app ((π).obj X₀)) ≫
        (valueIso cofibrantReplacement fibrantReplacement selfHomClassCompatibility X₀ X₀).hom =
      Functor.LaxMonoidal.ε (π) ≫
        (π).map (eHomEquiv PointedCGWH.{u, v}
          (cofibrantReplacement.q.app X₀ ≫ fibrantReplacement.r.app X₀)) :=
  (unitAdjoint_eq_iff_valueIso cofibrantReplacement fibrantReplacement selfHomClassCompatibility
    X₀ (derivedSmashHomAdjunction _) (derivedHomTransportAt _) _).1
      (unitAdjoint_eq_rightUnitor ((π).obj X₀)).symm

/-- The representing arrow is an isomorphism. -/
theorem unitAdjoint_isIso (X : Ho) :
    IsIso (ordinaryPointUnitAdjoint cofibrantReplacement.{u, v} fibrantReplacement
      selfHomClassCompatibility X (derivedSmashHomAdjunction X) (derivedHomTransportAt X)) := by
  rw [unitAdjoint_eq_rightUnitor]
  infer_instance

/-- Every ordinary point map of the pointed CGWH derived self-enrichment is bijective. -/
theorem ordinaryPoint_bijective (X Y : Ho) :
    Function.Bijective (ordinaryPoint cofibrantReplacement.{u, v} fibrantReplacement
      selfHomClassCompatibility (X := X) (Y := Y)) :=
  (ordinaryPoint_bijective_iff_unitAdjoint_isIso cofibrantReplacement fibrantReplacement
    selfHomClassCompatibility X (derivedSmashHomAdjunction X) (derivedHomTransportAt X)).2
      (unitAdjoint_isIso X) Y

/-- The ordinary point of a morphism is its transported `S⁰`-Hom equivalence. -/
theorem ordinaryPoint_eq_sphereZeroHomEquiv {X Y : Ho} (f : X ⟶ Y) :
    ordinaryPoint cofibrantReplacement.{u, v} fibrantReplacement selfHomClassCompatibility f =
      sphereZeroHomEquiv cofibrantReplacement fibrantReplacement X Y f ≫
        ((derivedHomTransport cofibrantReplacement fibrantReplacement).hom.app (op X)).app Y := by
  rw [← ordinaryPoint_representation cofibrantReplacement fibrantReplacement
    selfHomClassCompatibility X (derivedSmashHomAdjunction X) (derivedHomTransportAt X) f,
    unitAdjoint_eq_rightUnitor, localizedPointHomEquiv_rightUnitor]

/-- On an original pointed map, the ordinary point is the projected curry followed by the map
from the original based mapping object. -/
theorem ordinaryPoint_map {X Y : PointedCGWH.{u, v}} (f : X ⟶ Y) :
    ordinaryPoint cofibrantReplacement.{u, v} fibrantReplacement selfHomClassCompatibility
        ((π).map f) =
      (π).map (MonoidalClosed.curry' f) ≫
        ((originalToDerived cofibrantReplacement fibrantReplacement
          selfHomClassCompatibility).app (op X)).app Y := by
  rw [ordinaryPoint_eq_sphereZeroHomEquiv, sphereZeroHomEquiv_transport]

end PointedCGWH
