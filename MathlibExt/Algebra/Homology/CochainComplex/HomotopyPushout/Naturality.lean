/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CochainComplex.HomotopyPushout.OrdinaryPushout

/-!
# Naturality of the ordinary-pushout comparison

Strict maps of spans give both native cone maps and ordinary pushout maps.
The canonical comparison is natural before any monicity condition is imposed.
The same short-complex map records all three maps in the signed-span cokernel
presentation. Thus earned quasi-isomorphisms compare natural constructions,
rather than unrelated choices of pushout objects.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CochainComplex.HomotopyPushout

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {X Y Z X' Y' Z' : CochainComplex C ℤ}
  (f : X ⟶ Y) (g : X ⟶ Z) (f' : X' ⟶ Y') (g' : X' ⟶ Z')
  (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z')
  (hf : f ≫ b = a ≫ f') (hg : g ≫ c = a ≫ g')

/-- The actual ordinary-pushout map of a map of spans. -/
def ordinaryMap : pushout f g ⟶ pushout f' g' :=
  pushout.map f g f' g' b c a hf hg

@[reassoc (attr := simp)]
theorem inl_ordinaryMap :
    pushout.inl f g ≫ ordinaryMap f g f' g' a b c hf hg =
      b ≫ pushout.inl f' g' := by
  simp [ordinaryMap]

@[reassoc (attr := simp)]
theorem inr_ordinaryMap :
    pushout.inr f g ≫ ordinaryMap f g f' g' a b c hf hg =
      c ≫ pushout.inr f' g' := by
  simp [ordinaryMap]

/-- The signed-span cokernel presentation is natural in the span. -/
def ordinarySequenceMap : ordinarySequence f g ⟶ ordinarySequence f' g' where
  τ₁ := a
  τ₂ := targetMap b c
  τ₃ := ordinaryMap f g f' g' a b c hf hg
  comm₁₂ := (signedSpanMap_targetMap f g f' g' a b c hf hg).symm
  comm₂₃ := by
    apply biprod.hom_ext'
    · simp [ordinarySequence, ordinaryTargetMap, targetMap,
        CategoryTheory.Abelian.BiproductToPushoutIsCokernel.biproductToPushout,
        Category.assoc]
    · simp [ordinarySequence, ordinaryTargetMap, targetMap,
        CategoryTheory.Abelian.BiproductToPushoutIsCokernel.biproductToPushout,
        Category.assoc]

/-- The native cone descendant commutes with the actual ordinary-pushout map. -/
@[reassoc]
theorem comparison_naturality :
    map f g f' g' a b c hf hg ≫ comparison f' g' =
      comparison f g ≫ ordinaryMap f g f' g' a b c hf hg := by
  simpa only [map, comparison, ordinarySequenceMap, ordinarySequence] using
    mappingCone.descShortComplex_naturality
      (ordinarySequenceMap f g f' g' a b c hf hg)

end CochainComplex.HomotopyPushout

