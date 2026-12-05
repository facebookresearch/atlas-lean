/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Subobject.SpecificPreservation

/-!
# Actual quotient comparisons under a particular preserved cokernel

The source and target subobject charts are the native underlying isomorphisms of
their mapped inclusions. Cokernel preservation concerns only the original
inclusion. Its projection square and its functoriality are native preservation
and cokernel-map equations, not prescribed comparison isomorphisms.
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits
universe u v u' v'

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable (F : C ⥤ D) [F.Additive]
variable {X : C} (B Z : Subobject X) (h : B ≤ Z)
variable [PreservesLimit (parallelPair B.arrow 0) F]
  [PreservesLimit (parallelPair Z.arrow 0) F]
variable [PreservesColimit (parallelPair (Subobject.ofLE B Z h) 0) F]

lemma mappedInclusion_square :
    F.map (Subobject.ofLE B Z h) ≫ (mappedSubobjectIso F Z).hom =
      (mappedSubobjectIso F B).hom ≫
        Subobject.ofLE _ _ (mappedSubobject_le F B Z h) := by
  apply (cancel_mono (mappedSubobject F Z).arrow).1
  rw [Category.assoc, mappedSubobjectIso_arrow, ← F.map_comp, Subobject.ofLE_arrow]
  rw [Category.assoc, Subobject.ofLE_arrow, mappedSubobjectIso_arrow]

/-- This is the preserved native cokernel followed by the actual mapped-inclusion chart. -/
def preservedQuotientIso :
    F.obj (cokernel (Subobject.ofLE B Z h)) ≅
      cokernel (Subobject.ofLE _ _ (mappedSubobject_le F B Z h)) :=
  PreservesCokernel.iso F (Subobject.ofLE B Z h) ≪≫
    cokernel.mapIso (F.map (Subobject.ofLE B Z h))
      (Subobject.ofLE _ _ (mappedSubobject_le F B Z h))
      (mappedSubobjectIso F B) (mappedSubobjectIso F Z) (mappedInclusion_square F B Z h)

@[reassoc]
lemma preservedQuotientIso_π :
    F.map (cokernel.π (Subobject.ofLE B Z h)) ≫ (preservedQuotientIso F B Z h).hom =
      (mappedSubobjectIso F Z).hom ≫ cokernel.π
        (Subobject.ofLE _ _ (mappedSubobject_le F B Z h)) := by
  rw [preservedQuotientIso, Iso.trans_hom, ← Category.assoc, PreservesCokernel.π_iso_hom]
  exact cokernel.π_desc _ _ _

/-- The native preserved-cokernel transport is natural for an actual commuting square. -/
lemma preservedCokernel_square {A₀ A₁ B₀ B₁ : C}
    (f : A₀ ⟶ A₁) (g : B₀ ⟶ B₁)
    [PreservesColimit (parallelPair f 0) F] [PreservesColimit (parallelPair g 0) F]
    (a : A₀ ⟶ B₀) (b : A₁ ⟶ B₁) (hs : f ≫ b = a ≫ g) :
    (PreservesCokernel.iso F f).hom ≫ cokernel.map (F.map f) (F.map g)
      (F.map a) (F.map b) (by rw [← F.map_comp, hs, F.map_comp]) =
      F.map (cokernel.map f g a b hs) ≫ (PreservesCokernel.iso F g).hom :=
  preserves_cokernel_iso_comp_cokernel_map F f g a b hs

end CategoryTheory.Functor
