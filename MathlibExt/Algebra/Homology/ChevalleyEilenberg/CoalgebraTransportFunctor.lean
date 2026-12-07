/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoalgebraNaturality
public import MathlibExt.CategoryTheory.Monoidal.SignedCoderivationComparison

/-!
# The CE coalgebra functor and its monoidal transports

The canonical exterior complex of a bracket-presented model is the
existing signed chain comonoid. Its Lie maps define a functor into the
native category of comonoids. Forgetting the coalgebra is naturally
isomorphic to the model's existing complex functor, with identity
exterior components.

An oplax monoidal functor receives this coalgebra functor through
`Functor.mapComon`. Monoidal natural isomorphisms give natural
coalgebra comparisons. Counit, coproduct and coaugmentation use the
native image structures and the canonical universe module tensor.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open Functor.OplaxMonoidal
open scoped ModuleCat.UniverseTensor

universe u v uD vD

namespace ChevalleyEilenberg.CoalgebraTransport

variable (R : Type u) [CommRing R]

local notation "M" => ModuleCat.{max u v} R
local notation "C" => ChainComplex M ℕ

local instance : HasFiniteBiproducts M := CategoryTheory.Abelian.hasFiniteBiproducts

local instance : MonoidalClosed M :=
  ModuleCat.UniverseScalarRestriction.monoidalClosed.{u, v} (R := R)

/-- A Lie map gives a morphism between the existing canonical CE coalgebras. -/
def coalgebraMap {L L' : Type v} [LieRing L] [LieAlgebra R L]
    [LieRing L'] [LieAlgebra R L'] (f : L →ₗ⁅R⁆ L') :
    nativeCoalgebra R L ⟶ nativeCoalgebra R L' where
  hom := nativeComplexMap R L f
  isComonHom_hom := nativeComplexMapIsComonHom R L f

/-- The coalgebra morphism has the canonical exterior chain map as its underlying map. -/
@[simp] theorem coalgebraMap_hom {L L' : Type v} [LieRing L] [LieAlgebra R L]
    [LieRing L'] [LieAlgebra R L'] (f : L →ₗ⁅R⁆ L') :
    (coalgebraMap R f).hom = nativeComplexMap R L f := rfl

/-- The canonical CE coalgebra construction is functorial on the existing model category. -/
def coalgebraFunctor : Model.{u, v} R ⥤ Comon C where
  obj X := nativeCoalgebra R X.carrier
  map f := coalgebraMap R f.lieHom
  map_id X := by
    apply Comon.ext
    exact nativeComplexMap_id R X.carrier
  map_comp {X Y Z} f g := by
    apply Comon.ext
    exact (nativeComplexMap_comp R X.carrier f.lieHom g.lieHom).symm

/-- Forgetting the canonical coalgebra keeps the canonical exterior complex. -/
@[simp] theorem coalgebraFunctor_obj_X (X : Model.{u, v} R) :
    ((coalgebraFunctor R).obj X).X = (canonicalChainData R X.carrier).complex := rfl

/-- The coalgebra functor sends a model map to its native exterior chain map. -/
@[simp] theorem coalgebraFunctor_map_hom {X Y : Model.{u, v} R} (f : X ⟶ Y) :
    ((coalgebraFunctor R).map f).hom = nativeComplexMap R X.carrier f.lieHom := rfl

/-- The existing model-to-canonical isomorphism compares the two complex constructions. -/
def complexIsoCanonical (X : Model.{u, v} R) :
    (Model.complexFunctor R).obj X ≅ ((coalgebraFunctor R).obj X).X :=
  (Model.complexFunctor R).mapIso (modelIsoCanonical R X)

/-- The comparison has identity maps on every exterior degree. -/
@[simp] theorem complexIsoCanonical_hom_f (X : Model.{u, v} R) (n : ℕ) :
    (complexIsoCanonical R X).hom.f n = 𝟙 (chainObject R X.carrier n) := by
  change ModuleCat.ofHom (exteriorPower.map n (LinearMap.id : X.carrier →ₗ[R] X.carrier)) = _
  rw [exteriorPower.map_id]
  rfl

/-- The model complex functor and the forgotten coalgebra functor are naturally isomorphic. -/
def complexComparison : Model.complexFunctor R ≅ coalgebraFunctor R ⋙ Comon.forget C :=
  NatIso.ofComponents (complexIsoCanonical R) (fun {X Y} f => by
    apply HomologicalComplex.hom_ext
    intro n
    change ((Model.complexFunctor R).map f ≫ (complexIsoCanonical R Y).hom).f n =
      ((complexIsoCanonical R X).hom ≫ nativeComplexMap R X.carrier f.lieHom).f n
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
      complexIsoCanonical_hom_f, complexIsoCanonical_hom_f,
      Category.comp_id, Category.id_comp, Model.complexFunctor_map_f, nativeComplexMap_f]
    rfl)

/-- The canonical CE counits form a natural transformation on the forgotten coalgebra functor. -/
def counit : coalgebraFunctor R ⋙ Comon.forget C ⟶
    (Functor.const (Model.{u, v} R)).obj (nativeUnitComplex.{u, v} R) where
  app X := nativeComplexCounit R X.carrier
  naturality X Y f := by
    change nativeComplexMap R X.carrier f.lieHom ≫ nativeComplexCounit R Y.carrier =
      nativeComplexCounit R X.carrier ≫ 𝟙 _
    rw [Category.comp_id]
    exact nativeComplexMap_counit R X.carrier f.lieHom

/-- The canonical coaugmentations form a natural transformation in the reverse direction. -/
def coaugmentation : (Functor.const (Model.{u, v} R)).obj (nativeUnitComplex.{u, v} R) ⟶
    coalgebraFunctor R ⋙ Comon.forget C where
  app X := nativeComplexCoaug R X.carrier
  naturality X Y f := by
    change 𝟙 _ ≫ nativeComplexCoaug R Y.carrier =
      nativeComplexCoaug R X.carrier ≫ nativeComplexMap R X.carrier f.lieHom
    rw [Category.id_comp]
    exact (nativeComplexMap_coaug R X.carrier f.lieHom).symm

/-- The natural coaugmentation splits the natural counit. -/
theorem coaugmentation_counit : coaugmentation R ≫ counit R = 𝟙 _ := by
  apply NatTrans.ext
  intro X
  exact nativeComplexCoaug_counit R X.carrier

/-- The canonical monoidal unit viewed as a comonoid. -/
abbrev unitCoalgebra : Comon C := Comon.trivial C

/-- The existing CE coaugmentation is a native comonoid morphism from the unit. -/
def coaugmentationMap (X : Model.{u, v} R) : unitCoalgebra R ⟶ (coalgebraFunctor R).obj X :=
  Comon.Hom.mk' (nativeComplexCoaug R X.carrier)
    (nativeComplexCoaug_counit R X.carrier) (nativeComplexCoaug_comul R X.carrier)

/-- The bundled coaugmentation has the original degreewise scalar insertion map. -/
@[simp] theorem coaugmentationMap_hom (X : Model.{u, v} R) :
    (coaugmentationMap R X).hom = nativeComplexCoaug R X.carrier := rfl

section ReceivingFunctor

variable {D : Type uD} [Category.{vD} D] [MonoidalCategory D]
  (F : C ⥤ D) [F.OplaxMonoidal]

/-- The native image comonoid functor receives the CE coalgebra functor. -/
def receivedFunctor : Model.{u, v} R ⥤ Comon D := coalgebraFunctor R ⋙ F.mapComon

/-- The received coalgebra has the actual functor image of the canonical chain complex. -/
@[simp] theorem receivedFunctor_obj_X (X : Model.{u, v} R) :
    ((receivedFunctor R F).obj X).X = F.obj (canonicalChainData R X.carrier).complex := rfl

/-- The received coalgebra morphism has the actual image of the canonical exterior chain map. -/
@[simp] theorem receivedFunctor_map_hom {X Y : Model.{u, v} R} (f : X ⟶ Y) :
    ((receivedFunctor R F).map f).hom = F.map (nativeComplexMap R X.carrier f.lieHom) := rfl

/-- The native image counit includes the oplax unit comparison. -/
@[simp] theorem receivedFunctor_counit (X : Model.{u, v} R) :
    ComonObj.counit (X := ((receivedFunctor R F).obj X).X) =
      F.map (nativeComplexCounit R X.carrier) ≫ η F := rfl

/-- The native image coproduct includes the oplax tensor comparison. -/
@[simp] theorem receivedFunctor_comul (X : Model.{u, v} R) :
    ComonObj.comul (X := ((receivedFunctor R F).obj X).X) =
      F.map (nativeComplexComul R X.carrier) ≫
        δ F (canonicalChainData R X.carrier).complex (canonicalChainData R X.carrier).complex := rfl

/-- Receiving a Lie map preserves its actual image counit square. -/
theorem receivedMap_counit {X Y : Model.{u, v} R} (f : X ⟶ Y) :
    F.map (nativeComplexMap R X.carrier f.lieHom) ≫
        (F.map (nativeComplexCounit R Y.carrier) ≫ η F) =
      F.map (nativeComplexCounit R X.carrier) ≫ η F := by
  rw [← Category.assoc, ← F.map_comp, nativeComplexMap_counit]

/-- Receiving a Lie map preserves its actual image coproduct square. -/
theorem receivedMap_comul {X Y : Model.{u, v} R} (f : X ⟶ Y) :
    ((receivedFunctor R F).map f).hom ≫
        ComonObj.comul (X := ((receivedFunctor R F).obj Y).X) =
      ComonObj.comul (X := ((receivedFunctor R F).obj X).X) ≫
        (((receivedFunctor R F).map f).hom ⊗ₘ ((receivedFunctor R F).map f).hom) :=
  IsComonHom.hom_comul _

/-- The received unit and CE coalgebra are joined by the native image of coaugmentation. -/
def receivedCoaugmentationMap (X : Model.{u, v} R) :
    F.mapComon.obj (unitCoalgebra R) ⟶ (receivedFunctor R F).obj X :=
  F.mapComon.map (coaugmentationMap R X)

/-- Receiving coaugmentation retains its original functor-image map. -/
@[simp] theorem receivedCoaugmentationMap_hom (X : Model.{u, v} R) :
    (receivedCoaugmentationMap R F X).hom = F.map (nativeComplexCoaug R X.carrier) := rfl

/-- The received coaugmentation splits the counit with the actual oplax unit comparison. -/
theorem receivedCoaugmentation_counit (X : Model.{u, v} R) :
    F.map (nativeComplexCoaug R X.carrier) ≫
        (F.map (nativeComplexCounit R X.carrier) ≫ η F) = η F := by
  rw [← Category.assoc, ← F.map_comp, nativeComplexCoaug_counit, F.map_id, Category.id_comp]

/-- The received coaugmentation satisfies the native image-comonoid coproduct equation. -/
theorem receivedCoaugmentation_comul (X : Model.{u, v} R) :
    (receivedCoaugmentationMap R F X).hom ≫
        ComonObj.comul (X := ((receivedFunctor R F).obj X).X) =
      ComonObj.comul (X := (F.mapComon.obj (unitCoalgebra R)).X) ≫
        ((receivedCoaugmentationMap R F X).hom ⊗ₘ (receivedCoaugmentationMap R F X).hom) :=
  IsComonHom.hom_comul _

end ReceivingFunctor

section NaturalComparison

variable {D : Type uD} [Category.{vD} D] [Preadditive D] [MonoidalCategory D]
  [MonoidalPreadditive D] {F G : C ⥤ D} [F.Monoidal] [G.Monoidal]
  (e : F ≅ G) [NatTrans.IsMonoidal e.hom]

/-- A monoidal natural isomorphism compares the complete received CE coalgebra functors. -/
def receivedComparison : receivedFunctor R F ≅ receivedFunctor R G :=
  Functor.isoWhiskerLeft (coalgebraFunctor R) (SignedCoderivation.mapComonNatIso e)

/-- The received natural comparison has exactly the original component of the functor iso. -/
@[simp] theorem receivedComparison_hom (X : Model.{u, v} R) :
    ((receivedComparison R e).hom.app X).hom =
      e.hom.app (canonicalChainData R X.carrier).complex := rfl

/-- The reverse coalgebra comparison has the original inverse component. -/
@[simp] theorem receivedComparison_inv (X : Model.{u, v} R) :
    ((receivedComparison R e).inv.app X).hom =
      e.inv.app (canonicalChainData R X.carrier).complex := rfl

/-- The coalgebra comparison identifies the actual counits of the two received complexes. -/
theorem receivedComparison_counit (X : Model.{u, v} R) :
    e.hom.app (canonicalChainData R X.carrier).complex ≫
        (G.map (nativeComplexCounit R X.carrier) ≫ η G) =
      F.map (nativeComplexCounit R X.carrier) ≫ η F :=
  SignedCoderivation.natIso_counit e _

/-- The coalgebra comparison identifies the actual coproducts of the two received complexes. -/
theorem receivedComparison_comul (X : Model.{u, v} R) :
    e.hom.app (canonicalChainData R X.carrier).complex ≫
        (G.map (nativeComplexComul R X.carrier) ≫ δ G _ _) =
      (F.map (nativeComplexComul R X.carrier) ≫ δ F _ _) ≫
        (e.hom.app (canonicalChainData R X.carrier).complex ⊗ₘ
          e.hom.app (canonicalChainData R X.carrier).complex) :=
  SignedCoderivation.natIso_comul e _

/-- The original natural comparison also respects the received coaugmentation maps. -/
theorem receivedComparison_coaugmentation (X : Model.{u, v} R) :
    F.map (nativeComplexCoaug R X.carrier) ≫
        e.hom.app (canonicalChainData R X.carrier).complex =
      e.hom.app (nativeUnitComplex.{u, v} R) ≫ G.map (nativeComplexCoaug R X.carrier) :=
  e.hom.naturality _

end NaturalComparison

/-- Native monoidal structure transport gives a comparison without a separate receiving structure. -/
def receivedTransportedComparison {D : Type uD} [Category.{vD} D] [Preadditive D]
    [MonoidalCategory D] [MonoidalPreadditive D] {F G : C ⥤ D} [F.Monoidal] (e : F ≅ G) :
    letI : G.Monoidal := Functor.Monoidal.transport e
    receivedFunctor R F ≅ receivedFunctor R G := by
  letI : G.Monoidal := Functor.Monoidal.transport e
  letI : NatTrans.IsMonoidal e.hom := Functor.Monoidal.natTransIsMonoidal_of_transport e
  exact receivedComparison R e

end ChevalleyEilenberg.CoalgebraTransport
