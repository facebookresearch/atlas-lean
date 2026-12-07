/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoalgebraFunctorTransport
public import MathlibExt.CategoryTheory.Monoidal.SignedCoderivationComparison
public import Mathlib.CategoryTheory.Monoidal.FunctorCategory

/-!
# Natural families of exterior CE coderivations

The exterior boundary and parity are natural endomorphisms on the
existing category of bracket-presented models. The primitive
coproduct is natural into the pointwise tensor square. Its
coderivation equation and zero-counit equation are equalities of
natural transformations.

These families pass through additive oplax monoidal functors. A
monoidal natural isomorphism compares the received families, including
their actual tensor and unit comparisons. No choice of basis or
scalar presentation enters the constructions.
-/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory
open CategoryTheory.SignedCoderivation
open Functor.OplaxMonoidal

universe u v uD vD

namespace ChevalleyEilenberg.FunctorTransport

variable (R : Type u) [CommRing R]

local notation "C" => ModuleCat.UniverseScalarRestriction.Modules.{u, v} R

/-- The exterior map of a Lie map in the canonical universe module category. -/
def exteriorMap {L L' : Type v} [LieRing L] [LieAlgebra R L]
    [LieRing L'] [LieAlgebra R L'] (f : L →ₗ⁅R⁆ L') :
    exteriorObject R L ⟶ exteriorObject R L' :=
  ModuleCat.ofHom (ExteriorAlgebra.map f.toLinearMap).toLinearMap

/-- The exterior map retains the native exterior-algebra map on elements. -/
@[simp] theorem exteriorMap_apply {L L' : Type v} [LieRing L] [LieAlgebra R L]
    [LieRing L'] [LieAlgebra R L'] (f : L →ₗ⁅R⁆ L') (a : ExteriorAlgebra R L) :
    (exteriorMap R f).hom a = ExteriorAlgebra.map f.toLinearMap a := rfl

/-- Exterior maps of identity Lie maps are identities. -/
@[simp] theorem exteriorMap_id (L : Type v) [LieRing L] [LieAlgebra R L] :
    exteriorMap R (LieHom.id : L →ₗ⁅R⁆ L) = 𝟙 (exteriorObject R L) := by
  change ModuleCat.ofHom (ExteriorAlgebra.map (LinearMap.id : L →ₗ[R] L)).toLinearMap = _
  rw [ExteriorAlgebra.map_id]
  rfl

/-- Exterior maps compose in the order of their underlying Lie maps. -/
theorem exteriorMap_comp {L L' L'' : Type v} [LieRing L] [LieAlgebra R L]
    [LieRing L'] [LieAlgebra R L'] [LieRing L''] [LieAlgebra R L'']
    (f : L →ₗ⁅R⁆ L') (g : L' →ₗ⁅R⁆ L'') :
    exteriorMap R f ≫ exteriorMap R g = exteriorMap R (g.comp f) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  exact congrArg (fun h : ExteriorAlgebra R L →ₐ[R] ExteriorAlgebra R L'' => h a)
    (ExteriorAlgebra.map_comp_map f.toLinearMap g.toLinearMap)

/-- The exterior carrier of a model is functorial through the existing Lie-map category. -/
def exteriorFunctor : Model.{u, v} R ⥤ C where
  obj X := exteriorObject R X.carrier
  map f := exteriorMap R f.lieHom
  map_id X := exteriorMap_id R X.carrier
  map_comp f g := (exteriorMap_comp R f.lieHom g.lieHom).symm

/-- Exterior Lie maps commute with the categorical boundary. -/
theorem exteriorMap_boundary {L L' : Type v} [LieRing L] [LieAlgebra R L]
    [LieRing L'] [LieAlgebra R L'] (f : L →ₗ⁅R⁆ L') :
    boundaryHom R L ≫ exteriorMap R f = exteriorMap R f ≫ boundaryHom R L' := by
  apply ModuleCat.hom_ext
  exact boundary_naturality R L f

/-- Exterior Lie maps commute with the grade involution. -/
theorem exteriorMap_parity {L L' : Type v} [LieRing L] [LieAlgebra R L]
    [LieRing L'] [LieAlgebra R L'] (f : L →ₗ⁅R⁆ L') :
    parityHom R L ≫ exteriorMap R f = exteriorMap R f ≫ parityHom R L' := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  exact (ExteriorAlgebra.involute_map_apply f.toLinearMap a).symm

/-- Exterior Lie maps respect the categorical primitive coproduct. -/
theorem exteriorMap_comul {L L' : Type v} [LieRing L] [LieAlgebra R L]
    [LieRing L'] [LieAlgebra R L'] (f : L →ₗ⁅R⁆ L') :
    exteriorMap R f ≫ coproductHom R L' =
      coproductHom R L ≫ (exteriorMap R f ⊗ₘ exteriorMap R f) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  exact (ExteriorAlgebra.coproduct_naturality f.toLinearMap a).symm

/-- Exterior Lie maps respect the counit in the lifted regular unit. -/
theorem exteriorMap_counit {L L' : Type v} [LieRing L] [LieAlgebra R L]
    [LieRing L'] [LieAlgebra R L'] (f : L →ₗ⁅R⁆ L') :
    exteriorMap R f ≫ counitHom R L' = counitHom R L := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  exact congrArg ULift.up (ExteriorAlgebra.algebraMapInv_map f.toLinearMap a)

/-- The CE boundary is a natural endomorphism of the exterior family. -/
def boundary : exteriorFunctor R ⟶ exteriorFunctor R where
  app X := boundaryHom R X.carrier
  naturality X Y f := (exteriorMap_boundary R f.lieHom).symm

/-- The exterior grade involution is a natural endomorphism. -/
def parity : exteriorFunctor R ⟶ exteriorFunctor R where
  app X := parityHom R X.carrier
  naturality X Y f := (exteriorMap_parity R f.lieHom).symm

/-- The primitive exterior coproduct is natural into the pointwise tensor square. -/
def coproduct : exteriorFunctor R ⟶ exteriorFunctor R ⊗ exteriorFunctor R where
  app X := coproductHom R X.carrier
  naturality X Y f := exteriorMap_comul R f.lieHom

/-- The exterior augmentation is natural into the constant lifted regular unit. -/
def counit : exteriorFunctor R ⟶ (Functor.const (Model.{u, v} R)).obj (𝟙_ C) where
  app X := counitHom R X.carrier
  naturality X Y f := by
    change exteriorMap R f.lieHom ≫ counitHom R Y.carrier = counitHom R X.carrier ≫ 𝟙 _
    rw [Category.comp_id]
    exact exteriorMap_counit R f.lieHom

/-- The signed tensor boundary is natural on the pointwise exterior tensor square. -/
def tensorBoundary : exteriorFunctor R ⊗ exteriorFunctor R ⟶
    exteriorFunctor R ⊗ exteriorFunctor R where
  app X := tensorEnd (parityHom R X.carrier) (boundaryHom R X.carrier)
  naturality X Y f :=
    (tensorEnd_naturality _ _ _ _ _ (exteriorMap_parity R f.lieHom)
      (exteriorMap_boundary R f.lieHom)).symm

/-- The family boundary is square-zero as a natural transformation. -/
theorem boundary_square : boundary R ≫ boundary R = 0 := by
  apply NatTrans.ext
  intro X
  exact boundaryHom_square R X.carrier

/-- The family parity is an involution as a natural transformation. -/
theorem parity_square : parity R ≫ parity R = 𝟙 (exteriorFunctor R) := by
  apply NatTrans.ext
  intro X
  exact parityHom_square R X.carrier

/-- The family boundary is odd relative to the family parity. -/
theorem boundary_odd : parity R ≫ boundary R = -(boundary R ≫ parity R) := by
  apply NatTrans.ext
  intro X
  exact boundaryHom_odd R X.carrier

/-- The family signed tensor boundary is square-zero. -/
theorem tensorBoundary_square : tensorBoundary R ≫ tensorBoundary R = 0 := by
  apply NatTrans.ext
  intro X
  exact categorical_tensorBoundary_square R X.carrier

/-- The natural exterior counit annihilates the natural CE boundary. -/
theorem boundary_counit : boundary R ≫ counit R = 0 := by
  apply NatTrans.ext
  intro X
  exact boundaryHom_counit R X.carrier

/-- The CE coderivation equation is an equality of natural transformations. -/
theorem boundary_coproduct : boundary R ≫ coproduct R = coproduct R ≫ tensorBoundary R := by
  apply NatTrans.ext
  intro X
  exact boundaryHom_comul R X.carrier

section ReceivingFunctor

variable {D : Type uD} [Category.{vD} D] [Preadditive D] [MonoidalCategory D]
  [MonoidalPreadditive D] (F : C ⥤ D) [F.Additive] [F.OplaxMonoidal]

/-- An additive oplax monoidal functor receives the natural exterior family. -/
abbrev receivedExteriorFunctor : Model.{u, v} R ⥤ D := exteriorFunctor R ⋙ F

/-- The received natural boundary uses the actual functor image at every model. -/
def receivedBoundary : receivedExteriorFunctor R F ⟶ receivedExteriorFunctor R F where
  app X := F.map (boundaryHom R X.carrier)
  naturality X Y f := (map_boundary_naturality F _ _ _ (exteriorMap_boundary R f.lieHom)).symm

/-- The received natural parity uses the actual functor image. -/
def receivedParity : receivedExteriorFunctor R F ⟶ receivedExteriorFunctor R F where
  app X := F.map (parityHom R X.carrier)
  naturality X Y f := (map_boundary_naturality F _ _ _ (exteriorMap_parity R f.lieHom)).symm

/-- The received natural coproduct uses the native oplax tensor comparison. -/
def receivedCoproduct : receivedExteriorFunctor R F ⟶
    receivedExteriorFunctor R F ⊗ receivedExteriorFunctor R F where
  app X := F.map (coproductHom R X.carrier) ≫ δ F _ _
  naturality X Y f := map_comul_naturality F _ _ _ (exteriorMap_comul R f.lieHom)

/-- The received natural counit uses the native oplax unit comparison. -/
def receivedCounit : receivedExteriorFunctor R F ⟶
    (Functor.const (Model.{u, v} R)).obj (𝟙_ D) where
  app X := F.map (counitHom R X.carrier) ≫ η F
  naturality X Y f := by
    rw [Category.comp_id]
    exact map_counit_naturality F _ _ _ (exteriorMap_counit R f.lieHom)

/-- The signed tensor boundary of the received family is natural. -/
def receivedTensorBoundary : receivedExteriorFunctor R F ⊗ receivedExteriorFunctor R F ⟶
    receivedExteriorFunctor R F ⊗ receivedExteriorFunctor R F where
  app X := tensorEnd (F.map (parityHom R X.carrier)) (F.map (boundaryHom R X.carrier))
  naturality X Y f :=
    (map_tensorEnd_naturality F _ _ _ _ _ (exteriorMap_parity R f.lieHom)
      (exteriorMap_boundary R f.lieHom)).symm

/-- The received family boundary remains square-zero. -/
theorem receivedBoundary_square : receivedBoundary R F ≫ receivedBoundary R F = 0 := by
  apply NatTrans.ext
  intro X
  exact mapped_boundary_square R X.carrier F

/-- The received natural parity remains an involution. -/
theorem receivedParity_square : receivedParity R F ≫ receivedParity R F =
    𝟙 (receivedExteriorFunctor R F) := by
  apply NatTrans.ext
  intro X
  exact mapped_parity_square R X.carrier F

/-- The received boundary remains odd relative to the received natural parity. -/
theorem receivedBoundary_odd : receivedParity R F ≫ receivedBoundary R F =
    -(receivedBoundary R F ≫ receivedParity R F) := by
  apply NatTrans.ext
  intro X
  exact mapped_boundary_odd R X.carrier F

/-- The received signed tensor family remains square-zero. -/
theorem receivedTensorBoundary_square :
    receivedTensorBoundary R F ≫ receivedTensorBoundary R F = 0 := by
  apply NatTrans.ext
  intro X
  exact mapped_tensorBoundary_square R X.carrier F

/-- The received counit annihilates the received natural boundary. -/
theorem receivedBoundary_counit : receivedBoundary R F ≫ receivedCounit R F = 0 := by
  apply NatTrans.ext
  intro X
  exact mapped_boundary_counit R X.carrier F

/-- The received natural boundary satisfies the received natural coderivation equation. -/
theorem receivedBoundary_coproduct :
    receivedBoundary R F ≫ receivedCoproduct R F =
      receivedCoproduct R F ≫ receivedTensorBoundary R F := by
  apply NatTrans.ext
  intro X
  exact mapped_boundary_comul R X.carrier F

end ReceivingFunctor

section NaturalComparison

variable {D : Type uD} [Category.{vD} D] [Preadditive D] [MonoidalCategory D]
  [MonoidalPreadditive D] {F G : C ⥤ D} [F.Additive] [G.Additive]
  [F.Monoidal] [G.Monoidal] (e : F ≅ G) [NatTrans.IsMonoidal e.hom]

/-- The original functor comparison receives the whole exterior family. -/
def exteriorComparison : receivedExteriorFunctor R F ≅ receivedExteriorFunctor R G :=
  Functor.isoWhiskerLeft (exteriorFunctor R) e

/-- Each family comparison is the original functor comparison at the exterior carrier. -/
@[simp] theorem exteriorComparison_hom_app (X : Model.{u, v} R) :
    (exteriorComparison R e).hom.app X = e.hom.app (exteriorObject R X.carrier) := rfl

/-- The natural comparison intertwines the received family boundaries. -/
theorem exteriorComparison_boundary :
    receivedBoundary R F ≫ (exteriorComparison R e).hom =
      (exteriorComparison R e).hom ≫ receivedBoundary R G := by
  apply NatTrans.ext
  intro X
  exact e.hom.naturality (boundaryHom R X.carrier)

/-- The natural comparison intertwines the received family parities. -/
theorem exteriorComparison_parity :
    receivedParity R F ≫ (exteriorComparison R e).hom =
      (exteriorComparison R e).hom ≫ receivedParity R G := by
  apply NatTrans.ext
  intro X
  exact e.hom.naturality (parityHom R X.carrier)

/-- The family comparison respects the actual received counits. -/
theorem exteriorComparison_counit :
    (exteriorComparison R e).hom ≫ receivedCounit R G = receivedCounit R F := by
  apply NatTrans.ext
  intro X
  exact natIso_counit e (counitHom R X.carrier)

/-- The family comparison respects the actual received coproducts. -/
theorem exteriorComparison_coproduct :
    (exteriorComparison R e).hom ≫ receivedCoproduct R G =
      receivedCoproduct R F ≫ ((exteriorComparison R e).hom ⊗ₘ (exteriorComparison R e).hom) := by
  apply NatTrans.ext
  intro X
  exact natIso_comul e (coproductHom R X.carrier)

/-- The tensor of family comparisons intertwines the received signed tensor boundaries. -/
theorem exteriorComparison_tensorBoundary :
    receivedTensorBoundary R F ≫ ((exteriorComparison R e).hom ⊗ₘ (exteriorComparison R e).hom) =
      ((exteriorComparison R e).hom ⊗ₘ (exteriorComparison R e).hom) ≫
        receivedTensorBoundary R G := by
  apply NatTrans.ext
  intro X
  exact natIso_tensorEnd e (parityHom R X.carrier) (boundaryHom R X.carrier)

end NaturalComparison

end ChevalleyEilenberg.FunctorTransport
