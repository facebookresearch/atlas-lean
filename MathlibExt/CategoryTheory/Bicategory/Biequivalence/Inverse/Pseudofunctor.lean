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

public import MathlibExt.CategoryTheory.Bicategory.Biequivalence.Inverse.Associator

/-!
# The chosen inverse pseudofunctor and its biequivalence property

The chosen prelax carrier and its exact identity/composition isomorphisms assemble into a
pseudofunctor. Its hom functors and selected object representatives make it a biequivalence
in the reverse direction. No comparison equivalence or QuasiInverse is constructed.
-/

@[expose] public section

namespace CategoryTheory.Pseudofunctor.IsBiequivalence

open Bicategory

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C]
  {F : B ⥤ᵖ C}

/-- The pseudofunctor with exactly the chosen object, hom and comparison data.
It uses precisely the five named lifting declarations for the oplax obligations. -/
noncomputable def inversePseudofunctor (hF : F.IsBiequivalence) : C ⥤ᵖ B := by
  let O : C ⥤ᵒᵖᴸ B :=
    { toPrelaxFunctor := inversePrelax hF
      mapId := fun c => (inversePrelaxMapIdIso hF c).hom
      mapComp := fun f g => (inversePrelaxMapCompIso hF f g).hom
      mapComp_naturality_left := fun η g =>
        inversePrelaxMapCompIso_naturality_left hF η g
      mapComp_naturality_right := fun {_ _ _} f {_ _} η =>
        inversePrelaxMapCompIso_naturality_right hF f η
      map₂_associator := fun f g h =>
        inversePrelaxMapCompIso_associator hF f g h
      map₂_leftUnitor := fun f => inversePrelaxMapIdIso_leftUnitor hF f
      map₂_rightUnitor := fun f => inversePrelaxMapIdIso_rightUnitor hF f }
  let core : O.PseudoCore :=
    { mapIdIso := fun c => inversePrelaxMapIdIso hF c
      mapCompIso := fun f g => inversePrelaxMapCompIso hF f g
      mapIdIso_hom := by
        intro c
        rfl
      mapCompIso_hom := by
        intro a b c f g
        rfl }
  exact Pseudofunctor.mkOfOplax O core

/-- The entire underlying prelax functor is the chosen one, not a surrogate
with only the same object function. -/
theorem inversePseudofunctor_toPrelaxFunctor (hF : F.IsBiequivalence) :
    (inversePseudofunctor hF).toPrelaxFunctor = inversePrelax hF :=
  rfl

@[simp]
theorem inversePseudofunctor_obj (hF : F.IsBiequivalence) (c : C) :
    (inversePseudofunctor hF).obj c = objPreimage hF c :=
  rfl

/-- Every hom functor is the actual transport followed by the chosen local
categorical inverse, retaining all target two-cells. -/
theorem inversePseudofunctor_mapFunctor (hF : F.IsBiequivalence) (c d : C) :
    (inversePseudofunctor hF).toPrelaxFunctor.mapFunctor c d =
      inverseHomFunctor hF c d :=
  rfl

/-- The whole identity isomorphism is the specified fully faithful lift. -/
theorem inversePseudofunctor_mapId (hF : F.IsBiequivalence) (c : C) :
    (inversePseudofunctor hF).mapId c = inversePrelaxMapIdIso hF c :=
  rfl

/-- The whole compositor is the specified fully faithful lift. -/
theorem inversePseudofunctor_mapComp (hF : F.IsBiequivalence)
    {a b c : C} (f : a ⟶ b) (g : b ⟶ c) :
    (inversePseudofunctor hF).mapComp f g = inversePrelaxMapCompIso hF f g :=
  rfl


/-- The assembled chosen inverse pseudofunctor is itself a biequivalence.

Biessential surjectivity reflects the actual chosen equivalence
`F (objPreimage (F b)) ≌ F b` through the locally biequivalent original
pseudofunctor.  Local equivalence is the literal composite of transport with
the inverse of the chosen local categorical equivalence. -/
theorem inversePseudofunctor_isBiequivalence
    (hF : F.IsBiequivalence) :
    (inversePseudofunctor hF).IsBiequivalence where
  biessSurj b := by
    refine ⟨F.obj b, ?_⟩
    rw [inversePseudofunctor_obj]
    have hImage : Bicategory.IsEquivalent
        (F.obj (objPreimage hF (F.obj b))) (F.obj b) :=
      ⟨objObjPreimageEquivalence hF (F.obj b)⟩
    exact F.isEquivalent_of_map hF.isLocalBiequivalence
      hImage
  localEquivalence c d := by
    rw [inversePseudofunctor_mapFunctor]
    change
      (homTransport hF c d ⋙
        (localMapEquivalence hF c d).inverse).IsEquivalence
    have hTransport : (homTransport hF c d).IsEquivalence :=
      homTransport_isEquivalence hF c d
    have hInverse : ((localMapEquivalence hF c d).inverse).IsEquivalence :=
      inferInstance
    exact @Functor.isEquivalence_trans _ _ _ _ _ _
      (homTransport hF c d) (localMapEquivalence hF c d).inverse
      hTransport hInverse

/-- Existence form of the chosen inverse biequivalence.  This records only a
biequivalent pseudofunctor in the reverse direction, not comparison data making
it a quasi-inverse to `F`. -/
theorem exists_inverse_isBiequivalence (hF : F.IsBiequivalence) :
    ∃ G : C ⥤ᵖ B, G.IsBiequivalence :=
  ⟨inversePseudofunctor hF, inversePseudofunctor_isBiequivalence hF⟩

end CategoryTheory.Pseudofunctor.IsBiequivalence
