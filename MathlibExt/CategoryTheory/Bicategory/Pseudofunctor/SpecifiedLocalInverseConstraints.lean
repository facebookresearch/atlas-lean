/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.SpecifiedLocalInverseMaps

@[expose] public section

/-!
# Derived unit and compositor Isos of the specified local inverse

The original forward pseudofunctor constraints and SAME local
equivalence counits give both complete image comparisons. Fully
faithful lifting returns their actual inverse Hom Isos with both
triangles; no coherence or comparison outcome is an input.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe uB vB wB uC vC wC

open CategoryTheory
open scoped Bicategory

namespace CategoryTheory.Pseudofunctor.SpecifiedLocalInverse

/-- Transport an identity one-cell along an equality of its object. -/
def reindexId {E : Type uC} [Bicategory.{wC, vC} E] {a a' : E} (h : a = a') :
    (Pseudofunctor.homReindex h h).obj (𝟙 a) ≅ 𝟙 a' := by
  cases h
  exact Iso.refl _

/-- Transport composition along the three supplied endpoint equalities. -/
def reindexComp {E : Type uC} [Bicategory.{wC, vC} E]
    {a b c a' b' c' : E} (ha : a = a') (hb : b = b') (hc : c = c')
    (f : a ⟶ b) (g : b ⟶ c) :
    (Pseudofunctor.homReindex ha hc).obj (f ≫ g) ≅
      (Pseudofunctor.homReindex ha hb).obj f ≫ (Pseudofunctor.homReindex hb hc).obj g := by
  cases ha
  cases hb
  cases hc
  exact Iso.refl _

variable {B : Type uB} [Bicategory.{wB, vB} B]
  {C : Type uC} [Bicategory.{wC, vC} C]
  {F : B ⥤ᵖ C} (D : F.SpecifiedLocalInverse)

/-- The original forward Hom functor, reindexed by the chosen object section. -/
abbrev forward (a b : C) := F.toPrelaxFunctor.mapFunctor (D.obj a) (D.obj b) ⋙
  Pseudofunctor.homReindex (D.obj_section a) (D.obj_section b)

/-- The SAME forward native unitor after only the actual object-section retyping. -/
def forwardId (a : C) : (D.forward a a).obj (𝟙 (D.obj a)) ≅ 𝟙 a := by
  exact (Pseudofunctor.homReindex (D.obj_section a) (D.obj_section a)).mapIso (F.mapId (D.obj a)) ≪≫
    reindexId (D.obj_section a)

/-- The SAME forward native compositor after the three actual original object-section retypings. -/
def forwardComp {a b c : C} (f : D.obj a ⟶ D.obj b) (g : D.obj b ⟶ D.obj c) :
    (D.forward a c).obj (f ≫ g) ≅ (D.forward a b).obj f ≫ (D.forward b c).obj g := by
  exact (Pseudofunctor.homReindex (D.obj_section a) (D.obj_section c)).mapIso (F.mapComp f g) ≪≫
    reindexComp (D.obj_section a) (D.obj_section b) (D.obj_section c) (F.map f) (F.map g)

/-- The inverse unit image uses the SAME local counit and actual native forward unitor. -/
def mapIdImage (a : C) : (D.forwardEquivalence a a).functor.obj (D.prelax.map (𝟙 a)) ≅
    (D.forwardEquivalence a a).functor.obj (𝟙 (D.obj a)) := by
  exact D.mapIso (𝟙 a) ≪≫ (D.forwardId a).symm

/-- The actual inverse unitor is lifted through the SAME fully faithful original Hom comparison. -/
def mapId (a : C) : D.prelax.map (𝟙 a) ≅ 𝟙 (D.obj a) :=
  (D.forwardEquivalence a a).fullyFaithfulFunctor.preimageIso (D.mapIdImage a)

/-- The inverse compositor image retains BOTH local counits and the SAME original native compositor. -/
def mapCompImage {a b c : C} (f : a ⟶ b) (g : b ⟶ c) :
    (D.forwardEquivalence a c).functor.obj (D.prelax.map (f ≫ g)) ≅
      (D.forwardEquivalence a c).functor.obj (D.prelax.map f ≫ D.prelax.map g) := by
  exact D.mapIso (f ≫ g) ≪≫
    (Bicategory.whiskerLeftIso _ (D.mapIso g).symm ≪≫ Bicategory.whiskerRightIso (D.mapIso f).symm _) ≪≫
      (D.forwardComp (D.prelax.map f) (D.prelax.map g)).symm

/-- The actual inverse compositor is the SAME fully faithful lift, retaining both entire inverse triangles. -/
def mapComp {a b c : C} (f : a ⟶ b) (g : b ⟶ c) :
    D.prelax.map (f ≫ g) ≅ D.prelax.map f ≫ D.prelax.map g :=
  (D.forwardEquivalence a c).fullyFaithfulFunctor.preimageIso (D.mapCompImage f g)

end CategoryTheory.Pseudofunctor.SpecifiedLocalInverse
