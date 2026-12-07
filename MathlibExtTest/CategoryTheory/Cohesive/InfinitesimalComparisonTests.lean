/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.Cohesive.InfinitesimalComparison
import MathlibExtTest.CategoryTheory.Adjunction.InfinitesimalModalitiesTests

/-!
# Tests for infinitesimal shape and flat against cohesive shape and flat

The abstract consumers retain three independent category universes. The finite-chain example
supplies two cohesive adjoint strings over `Fin 3` and the Galois quadruple between `Fin 4` and
`Fin 3`; its ambient shape and flat are the infinitesimal shape and flat. In the one-object
category of `Multiplicative ℤ`, with pieces unit `z` and pieces comparison `z`, the comparison
with shape is `z`. These are ordinary category diagnostics, with no topos claim.
-/


noncomputable section

open CategoryTheory Limits Functor Cohesive

namespace MathlibExtTest.CohesiveInfinitesimalComparison

section IndependentUniverses

universe vC vR vB uC uR uB

variable {C : Type uC} [Category.{vC} C] {R : Type uR} [Category.{vR} R]
  {B : Type uB} [Category.{vB} B] [CohesiveStructure C B] [CohesiveStructure R B]
  {U V : C ⥤ R} {I : R ⥤ C} (a : U ⊣ I) (b : I ⊣ V)
  (p : U ⋙ CohesiveStructure.π₀ (C := R) (D := B) ≅ CohesiveStructure.π₀ (C := C) (D := B))

example (X : C) : a.unit.app X ≫ (infinitesimalShapeToShape a p).app X = (shape C B).η.app X :=
  congr_app (unit_infinitesimalShapeToShape a p) X

example (X : C) :
    (infinitesimalShapeToShape a p).app X =
      I.map ((CohesiveStructure.π₀DiscAdj (C := R) (D := B)).unit.app (U.obj X)) ≫
        (CohesiveStructure.disc (C := R) (D := B) ⋙ I).map (p.hom.app X) ≫
          (Adjunction.InfinitesimalComparison.discreteComparison a
            (CohesiveStructure.π₀DiscAdj (C := R) (D := B))
            (CohesiveStructure.π₀DiscAdj (C := C) (D := B)) p).hom.app
              ((CohesiveStructure.π₀ (C := C) (D := B)).obj X) :=
  Adjunction.InfinitesimalComparison.infinitesimalToShape_app a _ _ p X

example (X : C) :
    (flatToInfinitesimalFlat a b p).app X ≫ b.counit.app X = (flat C B).ε.app X :=
  congr_app (flatToInfinitesimalFlat_comp_counit a b p) X

-- The reassociated forms.
example {H : C ⥤ C} (h : (shape C B).toFunctor ⟶ H) :
    a.toMonad.η ≫ infinitesimalShapeToShape a p ≫ h = (shape C B).η ≫ h :=
  unit_infinitesimalShapeToShape_assoc a p h

example {H : C ⥤ C} (h : 𝟭 C ⟶ H) :
    flatToInfinitesimalFlat a b p ≫ b.toComonad.ε ≫ h = (flat C B).ε ≫ h :=
  flatToInfinitesimalFlat_comp_counit_assoc a b p h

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

abbrev pieces : restriction ⋙ CohesiveStructure.π₀ (C := Fin 3) (D := Fin 3) ≅
    CohesiveStructure.π₀ (C := Fin 4) (D := Fin 3) :=
  Functor.rightUnitor restriction

example : quadruple.adj₂.unit.app (1 : Fin 4) ≫
    (infinitesimalShapeToShape quadruple.adj₂ pieces).app 1 = (shape (Fin 4) (Fin 3)).η.app 1 :=
  congr_app (unit_infinitesimalShapeToShape quadruple.adj₂ pieces) 1

example : (flatToInfinitesimalFlat quadruple.adj₂ quadruple.adj₃ pieces).app (1 : Fin 4) ≫
    quadruple.adj₃.counit.app 1 = (flat (Fin 4) (Fin 3)).ε.app 1 :=
  congr_app (flatToInfinitesimalFlat_comp_counit quadruple.adj₂ quadruple.adj₃ pieces) 1

-- The ambient shape `![0, 2, 2, 3]` is the infinitesimal shape, and the ambient flat
-- `![0, 0, 2, 3]` is the infinitesimal flat.
example (x : Fin 4) : (shape (Fin 4) (Fin 3)).obj x = quadruple.infinitesimalShape.obj x := rfl
example (x : Fin 4) : (flat (Fin 4) (Fin 3)).obj x = quadruple.infinitesimalFlat.obj x := rfl
example : (shape (Fin 4) (Fin 3)).obj 1 = 2 := rfl

end Chains

namespace Twisted

open MathlibExtTest.InfinitesimalModalities.Twisted

instance cohesion : CohesiveStructure C C where
  adjointString :=
    { pieces := 𝟭 C
      discrete := 𝟭 C
      globalSections := 𝟭 C
      codiscrete := 𝟭 C
      adjunctions := ⟨twistedAdjunction, Adjunction.id, Adjunction.id⟩ }
  preservesFiniteProducts_π₀ := inferInstance
  fullyFaithfulDisc := Functor.FullyFaithful.id C

def pieces : 𝟭 C ⋙ CohesiveStructure.π₀ (C := C) (D := C) ≅
    CohesiveStructure.π₀ (C := C) (D := C) :=
  Functor.rightUnitor (𝟭 C) ≪≫ zIso

theorem toShape_eq_z :
    (infinitesimalShapeToShape (Adjunction.id (C := C)) pieces).app object =
      (z : object ⟶ object) := by
  have h := congr_app (unit_infinitesimalShapeToShape (Adjunction.id (C := C)) pieces) object
  change 𝟙 object ≫ _ = twistedAdjunction.unit.app object at h
  exact (Category.id_comp _).symm.trans (h.trans twisted_unit)

example : (infinitesimalShapeToShape (Adjunction.id (C := C)) pieces).app object ≠
    𝟙 object := by
  rw [toShape_eq_z]
  change (z : G) ≠ (1 : G)
  decide

example : (flatToInfinitesimalFlat (Adjunction.id (C := C)) Adjunction.id pieces).app object =
    𝟙 object := by
  have h := congr_app (flatToInfinitesimalFlat_comp_counit (Adjunction.id (C := C))
    Adjunction.id pieces) object
  change _ ≫ 𝟙 object = 𝟙 object at h
  exact (Category.comp_id _).symm.trans h

#print axioms toShape_eq_z

end Twisted

end MathlibExtTest.CohesiveInfinitesimalComparison
