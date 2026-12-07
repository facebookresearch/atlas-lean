/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author : @toskua, Avocado
-/
module

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Whiskering.Right.Basic

/-!
# Right whiskering vertical-composition coherence

Provides `mapCompSwap'`, `mapCompVcompNat`, `pfWhiskerRight_vcomp_nat`,
`pfWhiskerRightVcomp`, and its `hom`/`inv` app lemmas.
-/

@[expose] public section

namespace CategoryTheory

open Bicategory
open scoped Pseudofunctor.StrongTrans

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

namespace Pseudofunctor

section CoherenceBasic

variable {B₃ : Type u₂} [Bicategory.{w₂, v₂} B₃] {C₃ : Type u₃} [Bicategory.{w₃, v₃} C₃]

/-- The hom-direction companion of `mapCompSwap`. -/
@[reassoc]
lemma mapCompSwap' {D : Type u₂} [Bicategory.{w₂, v₂} D] {E : Type u₃} [Bicategory.{w₃, v₃} E]
    (K : D ⥤ᵖ E) {x y z w : D} (p : x ⟶ y) (q : y ⟶ z) (r : z ⟶ w) :
    (K.mapComp (p ≫ q) r).inv ≫ K.map₂ (α_ p q r).hom ≫ (K.mapComp p (q ≫ r)).hom =
      (K.mapComp p q).hom ▷ K.map r ≫ (α_ (K.map p) (K.map q) (K.map r)).hom ≫
        K.map p ◁ (K.mapComp q r).inv := by
  rw [← cancel_epi (K.mapComp (p ≫ q) r).hom, ← cancel_mono (K.mapComp p (q ≫ r)).inv]
  simp only [Iso.hom_inv_id_assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id,
    K.mapComp_assoc_left_hom_assoc]
  simp

/-- The pseudofunctor image of a vertically-pasted naturality square, in fully abstract form. -/
lemma mapCompVcompNat {X0 X1 Y0 Y1 Z0 Z1 : B₃} (H : B₃ ⥤ᵖ C₃)
    (m0 : X0 ⟶ X1) (p0 : X0 ⟶ Y0) (p1 : X1 ⟶ Y1) (m1 : Y0 ⟶ Y1)
    (q0 : Y0 ⟶ Z0) (q1 : Y1 ⟶ Z1) (m2 : Z0 ⟶ Z1)
    (n1 : m0 ≫ p1 ⟶ p0 ≫ m1) (n2 : m1 ≫ q1 ⟶ q0 ≫ m2) :
    H.map m0 ◁ (H.mapComp p1 q1).hom ≫
      ((α_ (H.map m0) (H.map p1) (H.map q1)).inv ≫
        ((H.mapComp m0 p1).inv ≫ H.map₂ n1 ≫
          (H.mapComp p0 m1).hom) ▷ H.map q1 ≫
        (α_ (H.map p0) (H.map m1) (H.map q1)).hom ≫
        H.map p0 ◁ ((H.mapComp m1 q1).inv ≫
          H.map₂ n2 ≫ (H.mapComp q0 m2).hom) ≫
        (α_ (H.map p0) (H.map q0) (H.map m2)).inv) =
      ((H.mapComp m0 (p1 ≫ q1)).inv ≫
        H.map₂ ((α_ m0 p1 q1).inv ≫
          n1 ▷ q1 ≫
          (α_ p0 m1 q1).hom ≫
          p0 ◁ n2 ≫
          (α_ p0 q0 m2).inv) ≫
        (H.mapComp (p0 ≫ q0) m2).hom) ≫
      (H.mapComp p0 q0).hom ▷ H.map m2 := by
  simp only [PrelaxFunctor.map₂_comp, H.map₂_whisker_right, H.map₂_whisker_left,
    Category.assoc]
  rw [H.mapCompSwap_assoc m0 p1 q1,
    H.mapCompSwap'_assoc p0 m1 q1,
    H.mapCompSwap_assoc p0 q0 m2]
  simp only [Bicategory.inv_hom_whiskerRight]
  bicategory

end CoherenceBasic

section CoherenceVcomp

variable {A₃ : Type u₁} [Bicategory.{w₁, v₁} A₃]
variable {B₃ : Type u₂} [Bicategory.{w₂, v₂} B₃]
variable {C₃ : Type u₃} [Bicategory.{w₃, v₃} C₃]

variable {F F' F'' : A₃ ⥤ᵖ B₃} (η : F ⟶ F') (η' : F' ⟶ F'') (H : B₃ ⥤ᵖ C₃)

lemma pfWhiskerRight_vcomp_nat {a b : A₃} (f : a ⟶ b) :
    H.map (F.map f) ◁ (H.mapComp (η.app b) (η'.app b)).hom ≫
      ((α_ (H.map (F.map f)) (H.map (η.app b)) (H.map (η'.app b))).inv ≫
        ((H.mapComp (F.map f) (η.app b)).inv ≫ H.map₂ (η.naturality f).hom ≫
          (H.mapComp (η.app a) (F'.map f)).hom) ▷ H.map (η'.app b) ≫
        (α_ (H.map (η.app a)) (H.map (F'.map f)) (H.map (η'.app b))).hom ≫
        H.map (η.app a) ◁ ((H.mapComp (F'.map f) (η'.app b)).inv ≫
          H.map₂ (η'.naturality f).hom ≫ (H.mapComp (η'.app a) (F''.map f)).hom) ≫
        (α_ (H.map (η.app a)) (H.map (η'.app a)) (H.map (F''.map f))).inv) =
      ((H.mapComp (F.map f) (η.app b ≫ η'.app b)).inv ≫
        H.map₂ ((α_ (F.map f) (η.app b) (η'.app b)).inv ≫
          (η.naturality f).hom ▷ η'.app b ≫
          (α_ (η.app a) (F'.map f) (η'.app b)).hom ≫
          η.app a ◁ (η'.naturality f).hom ≫
          (α_ (η.app a) (η'.app a) (F''.map f)).inv) ≫
        (H.mapComp (η.app a ≫ η'.app a) (F''.map f)).hom) ≫
      (H.mapComp (η.app a) (η'.app a)).hom ▷ H.map (F''.map f) := by
  simp only [PrelaxFunctor.map₂_comp, H.map₂_whisker_right, H.map₂_whisker_left,
    Category.assoc]
  rw [H.mapCompSwap_assoc (F.map f) (η.app b) (η'.app b),
    H.mapCompSwap'_assoc (η.app a) (F'.map f) (η'.app b),
    H.mapCompSwap_assoc (η.app a) (η'.app a) (F''.map f)]
  simp only [Bicategory.inv_hom_whiskerRight]
  bicategory

/-- `pfWhiskerRight - H` preserves composition only up to `H.mapComp`. -/
def pfWhiskerRightVcomp :
    pfWhiskerRight (η ≫ η') H ≅ pfWhiskerRight η H ≫ pfWhiskerRight η' H :=
  StrongTrans.isoMk (fun a => H.mapComp (η.app a) (η'.app a))
    (fun {_ _} f => pfWhiskerRight_vcomp_nat η η' H f)

@[simp] lemma pfWhiskerRightVcomp_hom_app (a : A₃) :
    (pfWhiskerRightVcomp (η := η) (η' := η') (H := H)).hom.as.app a =
      (H.mapComp (η.app a) (η'.app a)).hom :=
  rfl

@[simp] lemma pfWhiskerRightVcomp_inv_app (a : A₃) :
    (pfWhiskerRightVcomp (η := η) (η' := η') (H := H)).inv.as.app a =
      (H.mapComp (η.app a) (η'.app a)).inv :=
  rfl

end CoherenceVcomp

end Pseudofunctor

end CategoryTheory
