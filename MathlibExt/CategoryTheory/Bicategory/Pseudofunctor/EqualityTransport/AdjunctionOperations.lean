/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.EqualityTransport.MorphismMates
public import MathlibExt.CategoryTheory.Bicategory.Adjunction.Operations

/-! # Actual product, composite and mapped equality-transport adjunction caps -/

@[expose] public section

noncomputable section

namespace CategoryTheory

open Category Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans

universe u v w uX vX wX uY vY wY

/-- Both actual equality morphisms retain their whole product and all four parents. -/
theorem isEqualityMorphism_prod {C : Type u} [Category.{v} C]
    {D : Type uY} [Category.{vY} D] {a b : C} {c d : D}
    {f : a ⟶ b} {g : c ⟶ d} (hf : IsEqualityMorphism f) (hg : IsEqualityMorphism g) :
    IsEqualityMorphism (CategoryTheory.Prod.mkHom f g) := by
  rcases hf with ⟨p, rfl⟩
  rcases hg with ⟨q, rfl⟩
  cases p
  cases q
  exact ⟨rfl, rfl⟩

/-- The same entire pseudofunctor local action retains an actual equality morphism. -/
theorem isEqualityMorphism_map₂ {X : Type uX} [Bicategory.{wX, vX} X]
    {Y : Type uY} [Bicategory.{wY, vY} Y] (P : X ⥤ᵖ Y)
    {a b : X} {f g : a ⟶ b} {η : f ⟶ g} (hη : IsEqualityMorphism η) :
    IsEqualityMorphism (P.map₂ η) := by
  rcases hη with ⟨p, rfl⟩
  exact ⟨congrArg P.map p, PrelaxFunctor.map₂_eqToHom P.toPrelaxFunctor f g p⟩

/-- The actual identity adjunction retains its selected unit transport. -/
theorem isEqualityMorphism_idAdjUnit {B : Type u} [Bicategory.{w, v} B]
    [Bicategory.Strict B] (a : B) : IsEqualityMorphism (Bicategory.Adjunction.id a).unit :=
  isEqualityMorphism_inv (isEqualityTransport_rightUnitor (𝟙 a))

/-- Its same selected identity counit remains the actual opposite transport. -/
theorem isEqualityMorphism_idAdjCounit {B : Type u} [Bicategory.{w, v} B]
    [Bicategory.Strict B] (a : B) : IsEqualityMorphism (Bicategory.Adjunction.id a).counit :=
  isEqualityMorphism_hom (isEqualityTransport_rightUnitor (𝟙 a))

/-- The actual composite unit keeps both original units and all structural factors. -/
theorem isEqualityMorphism_compAdjUnit {B : Type u} [Bicategory.{w, v} B]
    [Bicategory.Strict B] {a b c : B} {f : a ⟶ b} {g : b ⟶ a}
    {h : b ⟶ c} {i : c ⟶ b} (A : f ⊣ g) (U : h ⊣ i)
    (hA : IsEqualityMorphism A.unit) (hU : IsEqualityMorphism U.unit) :
    IsEqualityMorphism (A.comp U).unit := by
  change IsEqualityMorphism (Bicategory.Adjunction.compUnit A U)
  rw [Bicategory.Adjunction.compUnit_eq_explicit]
  exact isEqualityMorphism_comp hA
    (isEqualityMorphism_comp
      (isEqualityMorphism_whiskerLeft f
        (isEqualityMorphism_inv (isEqualityTransport_leftUnitor g)))
      (isEqualityMorphism_comp
        (isEqualityMorphism_whiskerLeft f (isEqualityMorphism_whiskerRight hU g))
        (isEqualityMorphism_comp
          (isEqualityMorphism_whiskerLeft f
            (isEqualityMorphism_hom (isEqualityTransport_associator h i g)))
          (isEqualityMorphism_inv (isEqualityTransport_associator f h (i ≫ g))))))

/-- The actual composite counit retains both original counits and its complete structural word. -/
theorem isEqualityMorphism_compAdjCounit {B : Type u} [Bicategory.{w, v} B]
    [Bicategory.Strict B] {a b c : B} {f : a ⟶ b} {g : b ⟶ a}
    {h : b ⟶ c} {i : c ⟶ b} (A : f ⊣ g) (U : h ⊣ i)
    (hA : IsEqualityMorphism A.counit) (hU : IsEqualityMorphism U.counit) :
    IsEqualityMorphism (A.comp U).counit := by
  change IsEqualityMorphism (Bicategory.Adjunction.compCounit A U)
  rw [Bicategory.Adjunction.compCounit_eq_explicit]
  exact isEqualityMorphism_comp
    (isEqualityMorphism_hom (isEqualityTransport_associator i g (f ≫ h)))
    (isEqualityMorphism_comp
      (isEqualityMorphism_whiskerLeft i
        (isEqualityMorphism_inv (isEqualityTransport_associator g f h)))
      (isEqualityMorphism_comp
        (isEqualityMorphism_whiskerLeft i (isEqualityMorphism_whiskerRight hA h))
        (isEqualityMorphism_comp
          (isEqualityMorphism_whiskerLeft i
            (isEqualityMorphism_hom (isEqualityTransport_leftUnitor h))) hU)))

/-- Left-adjoint transport retains the actual given unit and the complete Iso. -/
theorem isEqualityMorphism_ofIsoLeftUnit {B : Type u} [Bicategory.{w, v} B]
    {a b : B} {f f' : a ⟶ b} {g : b ⟶ a} (A : f ⊣ g) (E : f ≅ f')
    (hA : IsEqualityMorphism A.unit) (hE : IsEqualityTransport E) :
    IsEqualityMorphism (A.ofIsoLeft E).unit :=
  isEqualityMorphism_comp hA (isEqualityMorphism_whiskerRight (isEqualityMorphism_hom hE) g)

/-- The same left-adjoint transport preserves its actual inverse and original counit. -/
theorem isEqualityMorphism_ofIsoLeftCounit {B : Type u} [Bicategory.{w, v} B]
    {a b : B} {f f' : a ⟶ b} {g : b ⟶ a} (A : f ⊣ g) (E : f ≅ f')
    (hA : IsEqualityMorphism A.counit) (hE : IsEqualityTransport E) :
    IsEqualityMorphism (A.ofIsoLeft E).counit :=
  isEqualityMorphism_comp (isEqualityMorphism_whiskerLeft g (isEqualityMorphism_inv hE)) hA

/-- The entire actual three-adjunction unit keeps all three original caps and reassociation. -/
theorem isEqualityMorphism_comp₃Unit {B : Type u} [Bicategory.{w, v} B]
    [Bicategory.Strict B] {a b c d : B} {f : a ⟶ b} {f' : b ⟶ a}
    {g : b ⟶ c} {g' : c ⟶ b} {h : c ⟶ d} {h' : d ⟶ c}
    (A : f ⊣ f') (U : g ⊣ g') (V : h ⊣ h')
    (hA : IsEqualityMorphism A.unit) (hU : IsEqualityMorphism U.unit)
    (hV : IsEqualityMorphism V.unit) :
    IsEqualityMorphism (Bicategory.Adjunction.comp₃ A U V).unit :=
  isEqualityMorphism_ofIsoLeftUnit ((A.comp U).comp V) (α_ f g h)
    (isEqualityMorphism_compAdjUnit (A.comp U) V (isEqualityMorphism_compAdjUnit A U hA hU) hV)
    (isEqualityTransport_associator f g h)

/-- The same entire three-adjunction counit preserves its full original inverse-cap word. -/
theorem isEqualityMorphism_comp₃Counit {B : Type u} [Bicategory.{w, v} B]
    [Bicategory.Strict B] {a b c d : B} {f : a ⟶ b} {f' : b ⟶ a}
    {g : b ⟶ c} {g' : c ⟶ b} {h : c ⟶ d} {h' : d ⟶ c}
    (A : f ⊣ f') (U : g ⊣ g') (V : h ⊣ h')
    (hA : IsEqualityMorphism A.counit) (hU : IsEqualityMorphism U.counit)
    (hV : IsEqualityMorphism V.counit) :
    IsEqualityMorphism (Bicategory.Adjunction.comp₃ A U V).counit :=
  isEqualityMorphism_ofIsoLeftCounit ((A.comp U).comp V) (α_ f g h)
    (isEqualityMorphism_compAdjCounit (A.comp U) V
      (isEqualityMorphism_compAdjCounit A U hA hU) hV)
    (isEqualityTransport_associator f g h)

/-- The full mapped adjunction unit preserves its actual mapId, original unit and mapComp. -/
theorem isEqualityMorphism_mapAdjUnit {X : Type uX} [Bicategory.{wX, vX} X]
    {Y : Type uY} [Bicategory.{wY, vY} Y] (P : X ⥤ᵖ Y)
    {a b : X} {f : a ⟶ b} {g : b ⟶ a} (A : f ⊣ g)
    (hId : IsEqualityTransport (P.mapId a)) (hU : IsEqualityMorphism A.unit)
    (hComp : IsEqualityTransport (P.mapComp f g)) :
    IsEqualityMorphism (P.mapAdjunction A).unit :=
  isEqualityMorphism_comp (isEqualityMorphism_inv hId)
    (isEqualityMorphism_comp (isEqualityMorphism_map₂ P hU) (isEqualityMorphism_hom hComp))

/-- The full mapped counit retains all three actual parent corrections and the original cap. -/
theorem isEqualityMorphism_mapAdjCounit {X : Type uX} [Bicategory.{wX, vX} X]
    {Y : Type uY} [Bicategory.{wY, vY} Y] (P : X ⥤ᵖ Y)
    {a b : X} {f : a ⟶ b} {g : b ⟶ a} (A : f ⊣ g)
    (hComp : IsEqualityTransport (P.mapComp g f)) (hC : IsEqualityMorphism A.counit)
    (hId : IsEqualityTransport (P.mapId b)) :
    IsEqualityMorphism (P.mapAdjunction A).counit :=
  isEqualityMorphism_comp (isEqualityMorphism_inv hComp)
    (isEqualityMorphism_comp (isEqualityMorphism_map₂ P hC) (isEqualityMorphism_hom hId))

end CategoryTheory
