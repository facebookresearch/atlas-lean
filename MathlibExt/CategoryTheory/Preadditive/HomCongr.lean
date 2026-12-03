/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.HomCongr
public import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# Additive postcomposition by an isomorphism

In a preadditive category, postcomposition by an isomorphism is an additive
equivalence of Hom groups. Its inverse laws use the native Hom congruence;
additivity comes from bilinearity of composition.
-/

@[expose] public section

namespace CategoryTheory.Iso

/-- For an object X in a preadditive category and an isomorphism e : Y ≅ Z,
postcomposition gives the additive equivalence `(X ⟶ Y) ≃+ (X ⟶ Z)`.
The forward map is `f ≫ e.hom` and the inverse is `f ≫ e.inv`. -/
def homPostcompAddEquiv {D : Type*} [Category* D] [Preadditive D]
    (X : D) {Y Z : D} (e : Y ≅ Z) : (X ⟶ Y) ≃+ (X ⟶ Z) where
  toFun f := f ≫ e.hom
  invFun f := f ≫ e.inv
  left_inv f := by
    have h := (Iso.homCongr (Iso.refl X) e).left_inv f
    simpa only [Iso.homCongr, Iso.refl_hom, Iso.refl_inv, Category.id_comp] using h
  right_inv f := by
    have h := (Iso.homCongr (Iso.refl X) e).right_inv f
    simpa only [Iso.homCongr, Iso.refl_hom, Iso.refl_inv, Category.id_comp] using h
  map_add' f g := @CategoryTheory.Preadditive.add_comp D _ _ X Y Z f g e.hom

end CategoryTheory.Iso
