/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CochainComplex.HomotopyPushout.Cocone
public import MathlibExt.Algebra.Homology.HomotopyCofiberMappingCone

/-!
# Naturality of homotopy-pushout descendants

A strict span map and a map of receiving complexes give a naturality square
for universal descendants when both target restrictions and the specified
homotopy witnesses are compatible. The proof reuses the general cofiber
naturality theorem on related indices. Pulling a cocone back along a strict
span map supplies this compatibility without a further hypothesis.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CochainComplex.HomotopyPushout.Cocone

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
variable {X Y Z X' Y' Z' W W' : CochainComplex C ℤ}
  (f : X ⟶ Y) (g : X ⟶ Z) (f' : X' ⟶ Y') (g' : X' ⟶ Z')
  (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z')
  (hf : f ≫ b = a ≫ f') (hg : g ≫ c = a ≫ g')

/-- Naturality includes the gluing witness on exactly the related indices
used by the native cofiber universal map. -/
@[reassoc]
theorem desc_naturality (s : Cocone f g W) (t : Cocone f' g' W') (k : W ⟶ W')
    (hl : b ≫ t.left = s.left ≫ k) (hr : c ≫ t.right = s.right ≫ k)
    (hh : ∀ i j : ℤ, j + 1 = i →
      a.f i ≫ t.homotopy.hom i j = s.homotopy.hom i j ≫ k.f j) :
    HomotopyPushout.map f g f' g' a b c hf hg ≫ t.desc = s.desc ≫ k := by
  let A : Arrow.mk (signedSpanMap f g) ⟶ Arrow.mk (signedSpanMap f' g') :=
    { left := a
      right := HomotopyPushout.targetMap b c
      w := (HomotopyPushout.signedSpanMap_targetMap f g f' g' a b c hf hg).symm }
  have ht : A.right ≫ t.targetMap = s.targetMap ≫ k := by
    apply biprod.hom_ext'
    · simpa [A, targetMap, HomotopyPushout.targetMap, Category.assoc] using hl
    · simpa [A, targetMap, HomotopyPushout.targetMap, Category.assoc] using hr
  have h := HomologicalComplex.homotopyCofiber.mapArrowHom_desc_naturality_of_rel
    (fun j : ℤ => ⟨j - 1, by simp⟩) A s.targetMap t.targetMap
    s.targetHomotopy t.targetHomotopy k ht (fun i j hij => by
      simpa [A, targetHomotopy, Homotopy.trans, Homotopy.ofEq] using hh i j hij)
  simpa only [HomologicalComplex.homotopyCofiber.mapArrowHom_eq_mappingCone_map,
    desc, HomotopyPushout.map, A] using h

/-- Pull a cocone back along a strict map of spans. -/
def precomp (t : Cocone f' g' W) : Cocone f g W where
  left := b ≫ t.left
  right := c ≫ t.right
  homotopy := (Homotopy.ofEq (by
    rw [← Category.assoc, ← Category.assoc, hf, hg]
    simp only [Category.assoc, Preadditive.comp_sub])).trans
      ((t.homotopy.compLeft a).trans (Homotopy.ofEq (by simp)))

@[simp]
theorem precomp_hom (t : Cocone f' g' W) (i j : ℤ) :
    (precomp f g f' g' a b c hf hg t).homotopy.hom i j =
      a.f i ≫ t.homotopy.hom i j := by
  simp [precomp, Homotopy.trans, Homotopy.ofEq]

/-- Pulling back the cocone agrees with precomposing its universal descendant. -/
@[reassoc]
theorem desc_precomp (t : Cocone f' g' W) :
    (precomp f g f' g' a b c hf hg t).desc =
      HomotopyPushout.map f g f' g' a b c hf hg ≫ t.desc := by
  symm
  simpa only [Category.comp_id] using
    desc_naturality f g f' g' a b c hf hg
      (precomp f g f' g' a b c hf hg t) t (𝟙 W)
      (by simp [precomp]) (by simp [precomp]) (by
        intro i j hij
        simp only [precomp_hom, HomologicalComplex.id_f, Category.comp_id])

end CochainComplex.HomotopyPushout.Cocone
