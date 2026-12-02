/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


/-
Portions of `isInitialIsoOfTensor` and `isInitialRightIsoOfTensor` are adapted from
Mathlib/CategoryTheory/Monoidal/PushoutProduct.lean, definitions `isInitialIso'`
and `isInitialIso`, respectively, at Mathlib commit
fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
Copyright (c) 2026 Jack McKoen. All rights reserved.
Licensed under the Apache License, Version 2.0, as described in the source project's
LICENSE file. Authors: Jack McKoen.
-/

-- Author: @toskua, Avocado
module

public import Mathlib.CategoryTheory.Monoidal.PushoutProduct
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal

/-!
# Initial maps and the pushout-product

In a monoidal category with pushouts, an initial-map pushout-product compares to a fixed tensor
map when both tensor objects involving the initial source are initial. The left comparison needs
`I ⊗ X.left` and `I ⊗ X.right`; the right comparison needs `X.left ⊗ I` and `X.right ⊗ I`. Each
comparison is the identity on the target.

Separate constructors obtain these premises from preservation of the empty colimit by right or
left tensor at both arrow endpoints.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

universe v u

open CategoryTheory Limits MonoidalCategory
open scoped MonoidalCategory

namespace CategoryTheory.MonoidalCategory.Arrow.PushoutProduct

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasPushouts C]

/-- In a monoidal category with pushouts, for initial `I` and initial `I ⊗ X.left` and `I ⊗
X.right`, the pushout-product of `I ⟶ K` with `X` is isomorphic to `K ◁ X.hom`, with
identity on its target. -/
noncomputable def isInitialIsoOfTensor
    (X : CategoryTheory.Arrow C) {I : C} (hI : IsInitial I) {K : C}
    (hA : IsInitial (I ⊗ X.left)) (hB : IsInitial (I ⊗ X.right)) :
    (CategoryTheory.Arrow.mk (hI.to K) □ X) ≅
      CategoryTheory.Arrow.mk (K ◁ X.hom) := by
  let F := curriedTensor C
  let hA' : IsInitial ((F.obj I).obj X.left) := hA
  let hB' : IsInitial ((F.obj I).obj X.right) := hB
  let _ : IsIso ((F.obj I).map X.hom) := isIso_of_isInitial hA' hB' _
  have hp : IsPushout ((F.map (hI.to K)).app X.left) ((F.obj I).map X.hom)
      (𝟙 ((F.obj K).obj X.left)) (hB'.to ((F.obj K).obj X.left)) :=
    .of_vert_isIso (sq := ⟨hA'.hom_ext _ _⟩)
  let d : pushout ((F.map (hI.to K)).app X.left) ((F.obj I).map X.hom) ⟶
      (F.obj K).obj X.right :=
    pushout.desc ((F.obj K).map X.hom) ((F.map (hI.to K)).app X.right)
      ((F.map (hI.to K)).naturality X.hom).symm
  have hcomm : hp.isoPushout.inv ≫ (F.obj K).map X.hom = d := by
    apply pushout.hom_ext
    · rw [hp.inl_isoPushout_inv_assoc, Category.id_comp]
      dsimp only [d]
      rw [pushout.inl_desc]
    · exact hB'.hom_ext _ _
  exact CategoryTheory.Arrow.isoMk' d ((F.obj K).map X.hom)
    hp.isoPushout.symm (Iso.refl _)
      (by simpa only [Iso.symm_hom, Iso.refl_hom, Category.comp_id] using hcomm)

/-- For initial `I` and initial `I ⊗ X.left` and `I ⊗ X.right`, the left initial-map Arrow
comparison has identity target map on `K ⊗ X.right`. -/
@[simp]
theorem isInitialIsoOfTensor_hom_right
    (X : CategoryTheory.Arrow C) {I : C} (hI : IsInitial I) {K : C}
    (hA : IsInitial (I ⊗ X.left)) (hB : IsInitial (I ⊗ X.right)) :
    (isInitialIsoOfTensor X hI (K := K) hA hB).hom.right =
      𝟙 (K ⊗ X.right) :=
  rfl

/-- In a monoidal category with pushouts, for initial `I`, preservation of the empty colimit by
both `tensorRight X.left` and `tensorRight X.right` gives the comparison `(I ⟶ K) □ X ≅
Arrow.mk (K ◁ X.hom)`. -/
noncomputable def isInitialIsoOfPreservesInitial
    (X : CategoryTheory.Arrow C) {I : C} (hI : IsInitial I) {K : C}
    [PreservesColimit (Functor.empty.{0} C) (tensorRight X.left)]
    [PreservesColimit (Functor.empty.{0} C) (tensorRight X.right)] :
    (CategoryTheory.Arrow.mk (hI.to K) □ X) ≅
      CategoryTheory.Arrow.mk (K ◁ X.hom) :=
  isInitialIsoOfTensor X hI
    (IsInitial.isInitialObj (tensorRight X.left) I hI)
    (IsInitial.isInitialObj (tensorRight X.right) I hI)

end CategoryTheory.MonoidalCategory.Arrow.PushoutProduct

namespace CategoryTheory.MonoidalCategory.Arrow.PushoutProduct

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasPushouts C]

/-- In a monoidal category with pushouts, for initial `I` and initial `X.left ⊗ I` and `X.right
⊗ I`, the horizontal pushout comparison gives `X □ (I ⟶ K) ≅ Arrow.mk (X.hom ▷ K)`, with
identity target map. -/
noncomputable def isInitialRightIsoOfTensor
    (X : CategoryTheory.Arrow C) {I : C} (hI : IsInitial I) {K : C}
    (hA : IsInitial (X.left ⊗ I)) (hB : IsInitial (X.right ⊗ I)) :
    (X □ CategoryTheory.Arrow.mk (hI.to K)) ≅
      CategoryTheory.Arrow.mk (X.hom ▷ K) := by
  let F := curriedTensor C
  let hA' : IsInitial ((F.obj X.left).obj I) := hA
  let hB' : IsInitial ((F.obj X.right).obj I) := hB
  let _ : IsIso ((F.map X.hom).app I) := isIso_of_isInitial hA' hB' _
  have hp : IsPushout ((F.map X.hom).app I) ((F.obj X.left).map (hI.to K))
      (hB'.to ((F.obj X.left).obj K)) (𝟙 ((F.obj X.left).obj K)) :=
    .of_horiz_isIso (sq := ⟨hA'.hom_ext _ _⟩)
  let d : pushout ((F.map X.hom).app I) ((F.obj X.left).map (hI.to K)) ⟶
      (F.obj X.right).obj K :=
    pushout.desc ((F.obj X.right).map (hI.to K)) ((F.map X.hom).app K)
      ((F.map X.hom).naturality (hI.to K)).symm
  have hcomm : hp.isoPushout.inv ≫ (F.map X.hom).app K = d := by
    apply pushout.hom_ext
    · exact hB'.hom_ext _ _
    · rw [hp.inr_isoPushout_inv_assoc, Category.id_comp]
      dsimp only [d]
      rw [pushout.inr_desc]
  exact CategoryTheory.Arrow.isoMk' d ((F.map X.hom).app K)
    hp.isoPushout.symm (Iso.refl _)
      (by simpa only [Iso.symm_hom, Iso.refl_hom, Category.comp_id] using hcomm)

/-- For initial `I` and initial `X.left ⊗ I` and `X.right ⊗ I`, the right initial-map Arrow
comparison has identity target map on `X.right ⊗ K`. -/
@[simp]
theorem isInitialRightIsoOfTensor_hom_right
    (X : CategoryTheory.Arrow C) {I : C} (hI : IsInitial I) {K : C}
    (hA : IsInitial (X.left ⊗ I)) (hB : IsInitial (X.right ⊗ I)) :
    (isInitialRightIsoOfTensor X hI (K := K) hA hB).hom.right =
      𝟙 (X.right ⊗ K) :=
  rfl

/-- Under the same initial `I`, `X.left ⊗ I` and `X.right ⊗ I` hypotheses, the inverse right
initial-map Arrow comparison also has identity target map on `X.right ⊗ K`. -/
@[simp]
theorem isInitialRightIsoOfTensor_inv_right
    (X : CategoryTheory.Arrow C) {I : C} (hI : IsInitial I) {K : C}
    (hA : IsInitial (X.left ⊗ I)) (hB : IsInitial (X.right ⊗ I)) :
    (isInitialRightIsoOfTensor X hI (K := K) hA hB).inv.right =
      𝟙 (X.right ⊗ K) :=
  rfl

/-- In a monoidal category with pushouts, for initial `I`, preservation of the empty colimit by
both `tensorLeft X.left` and `tensorLeft X.right` gives the right comparison `X □ (I ⟶ K) ≅
Arrow.mk (X.hom ▷ K)`. -/
noncomputable def isInitialRightIsoOfPreservesInitial
    (X : CategoryTheory.Arrow C) {I : C} (hI : IsInitial I) {K : C}
    [PreservesColimit (Functor.empty.{0} C) (tensorLeft X.left)]
    [PreservesColimit (Functor.empty.{0} C) (tensorLeft X.right)] :
    (X □ CategoryTheory.Arrow.mk (hI.to K)) ≅
      CategoryTheory.Arrow.mk (X.hom ▷ K) :=
  isInitialRightIsoOfTensor X hI
    (IsInitial.isInitialObj (tensorLeft X.left) I hI)
    (IsInitial.isInitialObj (tensorLeft X.right) I hI)

end CategoryTheory.MonoidalCategory.Arrow.PushoutProduct
