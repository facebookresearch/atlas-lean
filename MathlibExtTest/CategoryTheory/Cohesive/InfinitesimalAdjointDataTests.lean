/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Cohesive.InfinitesimalAdjointData
import MathlibExtTest.CategoryTheory.Adjunction.InfinitesimalModalitiesTests

/-!
# Consumers of infinitesimal adjoint data

The abstract consumers retain three independent category universes and assume no global limits;
they state the transport, uniqueness, component and factorization equations of the shape and flat
comparisons. The finite-chain example supplies two cohesive adjoint strings over `Fin 3` and the
four Galois adjoints between `Fin 4` and `Fin 3`. It is an ordinary categorical diagnostic, with no
topos or geometric realization claim.
-/

noncomputable section

open CategoryTheory Limits Functor Cohesive

namespace MathlibExtTest.InfinitesimalAdjointData

section IndependentUniverses

universe uC uR uB vC vR vB

variable {C : Type uC} [Category.{vC} C] {R : Type uR} [Category.{vR} R]
  {B : Type uB} [Category.{vB} B] [CohesiveStructure C B] [CohesiveStructure R B]
  {L I : R ⥤ C} {U V : C ⥤ R}

local notation "ΠA" => CohesiveStructure.π₀ (C := C) (D := B)
local notation "ΔA" => CohesiveStructure.disc (C := C) (D := B)
local notation "ΓA" => CohesiveStructure.Γ (C := C) (D := B)
local notation "ΠR" => CohesiveStructure.π₀ (C := R) (D := B)
local notation "ΔR" => CohesiveStructure.disc (C := R) (D := B)
local notation "ΓR" => CohesiveStructure.Γ (C := R) (D := B)
local notation "aA" => CohesiveStructure.π₀DiscAdj (C := C) (D := B)
local notation "aR" => CohesiveStructure.π₀DiscAdj (C := R) (D := B)
local notation "bA" => CohesiveStructure.discΓAdj (C := C) (D := B)
local notation "bR" => CohesiveStructure.discΓAdj (C := R) (D := B)

open InfinitesimalAdjoints

example (a : U ⊣ I) (p : U ⋙ ΠR ≅ ΠA) : ΠA ⊣ ΔR ⋙ I := matchedPiecesAdjunction a p

example (a : U ⊣ I) (p : U ⋙ ΠR ≅ ΠA) :
    discreteComparison a p = (matchedPiecesAdjunction a p).rightAdjointUniq aA := rfl

example (a : U ⊣ I) (p : U ⋙ ΠR ≅ ΠA) (Z : B) :
    (discreteComparison a p).hom.app Z =
        (aA).homEquiv ((ΔR ⋙ I).obj Z) Z ((matchedPiecesAdjunction a p).counit.app Z) ∧
      (discreteComparison a p).inv.app Z =
        (matchedPiecesAdjunction a p).homEquiv ((ΔA).obj Z) Z ((aA).counit.app Z) :=
  ⟨discreteComparison_hom_app a p Z, discreteComparison_inv_app a p Z⟩

example (a : U ⊣ I) (p : U ⋙ ΠR ≅ ΠA) (Z : B) :
    (discreteComparison a p).hom.app Z ≫ (discreteComparison a p).inv.app Z = 𝟙 _ ∧
      (discreteComparison a p).inv.app Z ≫ (discreteComparison a p).hom.app Z = 𝟙 _ :=
  ⟨Iso.hom_inv_id_app _ _, Iso.inv_hom_id_app _ _⟩

example (a : U ⊣ I) (p : U ⋙ ΠR ≅ ΠA) (X : C) :
    (shapeComparisonIso a p).hom.app X =
        (ΔR ⋙ I).map (p.hom.app X) ≫ (discreteComparison a p).hom.app ((ΠA).obj X) ∧
      (shapeComparisonIso a p).inv.app X =
        (discreteComparison a p).inv.app ((ΠA).obj X) ≫ (ΔR ⋙ I).map (p.inv.app X) :=
  ⟨shapeComparisonIso_hom_app a p X, shapeComparisonIso_inv_app a p X⟩

example (a : U ⊣ I) (X : C) :
    (embeddedShapeUnit a).app X = I.map ((aR).unit.app (U.obj X)) := rfl

example (a : U ⊣ I) (p : U ⋙ ΠR ≅ ΠA) :
    a.unit ≫ embeddedShapeUnit a = (a.comp aR).unit ∧
      (a.comp aR).unit ≫ (shapeComparisonIso a p).hom = (shape C B).η :=
  ⟨unit_comp_embeddedShapeUnit a, unit_comp_shapeComparisonIso a p⟩

example (a : U ⊣ I) (p : U ⋙ ΠR ≅ ΠA) (X : C) :
    a.unit.app X ≫ (infinitesimalToShape a p).app X = (shape C B).η.app X :=
  congr_app (unit_infinitesimalToShape a p) X

example (a : U ⊣ I) (p : U ⋙ ΠR ≅ ΠA) (X : C) :
    (infinitesimalToShape a p).app X = I.map ((aR).unit.app (U.obj X)) ≫
      (ΔR ⋙ I).map (p.hom.app X) ≫ (discreteComparison a p).hom.app ((ΠA).obj X) :=
  infinitesimalToShape_app a p X

example (a : U ⊣ I) (p : U ⋙ ΠR ≅ ΠA) {X Y : C} (f : X ⟶ Y) :
    a.toMonad.map f ≫ (infinitesimalToShape a p).app Y =
      (infinitesimalToShape a p).app X ≫ (shape C B).map f :=
  (infinitesimalToShape a p).naturality f

example (a : U ⊣ I) (b : I ⊣ V) (p : U ⋙ ΠR ≅ ΠA) : ΔA ⊣ V ⋙ ΓR :=
  matchedGammaAdjunction a b p

example (a : U ⊣ I) (b : I ⊣ V) (p : U ⋙ ΠR ≅ ΠA) (X : C) :
    (gammaComparison a b p).hom.app X =
        (bA).homEquiv ((V ⋙ ΓR).obj X) X ((matchedGammaAdjunction a b p).counit.app X) ∧
      (gammaComparison a b p).inv.app X =
        (matchedGammaAdjunction a b p).homEquiv ((ΓA).obj X) X ((bA).counit.app X) :=
  ⟨gammaComparison_hom_app a b p X, gammaComparison_inv_app a b p X⟩

example (a : U ⊣ I) (b : I ⊣ V) (p : U ⋙ ΠR ≅ ΠA) (X : C) :
    (flatComparisonIso a b p).hom.app X = (ΔR ⋙ I).map ((gammaComparison a b p).hom.app X) ≫
        (discreteComparison a p).hom.app ((ΓA).obj X) ∧
      (flatComparisonIso a b p).inv.app X = (discreteComparison a p).inv.app ((ΓA).obj X) ≫
        (ΔR ⋙ I).map ((gammaComparison a b p).inv.app X) :=
  ⟨flatComparisonIso_hom_app a b p X, flatComparisonIso_inv_app a b p X⟩

example (b : I ⊣ V) (X : C) :
    (embeddedFlatCounit (B := B) b).app X = I.map ((bR).counit.app (V.obj X)) := rfl

example (a : U ⊣ I) (b : I ⊣ V) (p : U ⋙ ΠR ≅ ΠA) :
    embeddedFlatCounit b ≫ b.counit = ((bR).comp b).counit ∧
      (flatComparisonIso a b p).hom ≫ (flat C B).ε = ((bR).comp b).counit ∧
        (flatComparisonIso a b p).inv ≫ ((bR).comp b).counit = (flat C B).ε :=
  ⟨embeddedFlatCounit_comp_counit b, flatComparisonIso_hom_comp_counit a b p,
    flatComparisonIso_inv_comp_counit a b p⟩

example (a : U ⊣ I) (b : I ⊣ V) (p : U ⋙ ΠR ≅ ΠA) (X : C) :
    (flatToInfinitesimal a b p).app X =
        (flatComparisonIso a b p).inv.app X ≫ I.map ((bR).counit.app (V.obj X)) ∧
      (flatToInfinitesimal a b p).app X ≫ b.counit.app X = (flat C B).ε.app X :=
  ⟨flatToInfinitesimal_app a b p X, congr_app (flatToInfinitesimal_comp_counit a b p) X⟩

example (d : InfinitesimalAdjointData (B := B) L I U V) :
    d.modality.unit = d.adjunctions.adj₂.unit ∧
      d.adjunctions.adj₂.unit ≫ d.toShape = (shape C B).η ∧
        d.fromFlat ≫ d.adjunctions.adj₃.counit = (flat C B).ε :=
  ⟨d.modality_unit, d.unit_toShape, d.fromFlat_counit⟩

example (d : InfinitesimalAdjointData (B := B) L I U V) :
    PreservesFiniteProducts d.adjunctions.infinitesimalReduction.toFunctor :=
  d.reduction_preservesFiniteProducts

end IndependentUniverses

namespace Chains

open MathlibExtTest.InfinitesimalModalities.Chains

instance reducedCohesion : CohesiveStructure (Fin 3) (Fin 3) where
  adjointString :=
    { pieces := 𝟭 _
      discrete := 𝟭 _
      globalSections := 𝟭 _
      codiscrete := 𝟭 _
      adjunctions := ⟨Adjunction.id, Adjunction.id, Adjunction.id⟩ }
  preservesFiniteProducts_π₀ := inferInstance
  fullyFaithfulDisc := Functor.FullyFaithful.id (Fin 3)

instance ambientCohesion : CohesiveStructure (Fin 4) (Fin 3) where
  adjointString :=
    { pieces := restriction
      discrete := right
      globalSections := exceptional
      codiscrete := afterExceptional
      adjunctions := ⟨restrict_right.adjunction, right_exceptional.adjunction,
        exceptional_after.adjunction⟩ }
  preservesFiniteProducts_π₀ := inferInstance
  fullyFaithfulDisc := Functor.FullyFaithful.ofFullyFaithful right

def data : InfinitesimalAdjointData (B := Fin 3) left right restriction exceptional where
  adjunctions := quadruple
  rightFullyFaithful := Functor.FullyFaithful.ofFullyFaithful right
  leftPreservesFiniteProducts := inferInstance
  piecesComparison := Functor.rightUnitor restriction

example : PreservesFiniteLimits data.modality.functor := inferInstance
example : PreservesFiniteProducts quadruple.infinitesimalReduction.toFunctor :=
  data.reduction_preservesFiniteProducts

example : data.modality.functor.obj (1 : Fin 4) = 2 := rfl
example : data.adjunctions.adj₂.unit.app (1 : Fin 4) ≫ data.toShape.app 1 =
    (shape (Fin 4) (Fin 3)).η.app 1 := congr_app data.unit_toShape 1
example : data.fromFlat.app (1 : Fin 4) ≫ data.adjunctions.adj₃.counit.app 1 =
    (flat (Fin 4) (Fin 3)).ε.app 1 := congr_app data.fromFlat_counit 1

-- The ambient shape `![0, 2, 2, 3]` is the infinitesimal shape, and the ambient flat
-- `![0, 0, 2, 3]` is the infinitesimal flat.
example (x : Fin 4) : (shape (Fin 4) (Fin 3)).obj x = quadruple.infinitesimalShape.obj x := rfl
example (x : Fin 4) : (flat (Fin 4) (Fin 3)).obj x = quadruple.infinitesimalFlat.obj x := rfl

#print axioms data
#print axioms InfinitesimalAdjoints.unit_infinitesimalToShape
#print axioms InfinitesimalAdjoints.flatToInfinitesimal_comp_counit

end Chains

end MathlibExtTest.InfinitesimalAdjointData
