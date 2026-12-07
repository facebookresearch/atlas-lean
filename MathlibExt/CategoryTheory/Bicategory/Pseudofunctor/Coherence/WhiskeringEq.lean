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

public import Mathlib.CategoryTheory.EqToHom
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Whiskering.Left
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Whiskering.Right.Basic

/-!
# Equality-induced transformations and pseudofunctor whiskering

Left and right whiskering of an equality-induced strong transformation are
isomorphic, by full modifications, to the equality-induced transformation
between the composite pseudofunctors. The right comparison retains the
mapped identity constraint of the outer pseudofunctor. The left comparison
has the original identity two-cell as its component.

The three bicategories have nine independent universe parameters. All
bicategories are weak; no strictness assumption or category structure on
pseudofunctor objects is used. These are bicategorical helpers, independent
of any chosen tricategory Data instance.
-/

@[expose] public section

namespace CategoryTheory.Pseudofunctor

open Bicategory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

universe wA wB wC vA vB vC uA uB uC

variable {A : Type uA} [instA : Bicategory.{wA, vA} A]
variable {B : Type uB} [instB : Bicategory.{wB, vB} B]
variable {C : Type uC} [instC : Bicategory.{wC, vC} C]

/-- The full modification comparison for right whiskering an equality-induced
strong transformation, using the actual native hom-category receiver. -/
def pfWhiskerRightEqToHom {F F' : A ⥤ᵖ B} (h : F = F') (G : B ⥤ᵖ C) :
    @Iso
      (@StrongTrans A instA C instC (F.comp G) (F'.comp G))
      (@StrongTrans.homCategory A instA C instC (F.comp G) (F'.comp G))
      (pfWhiskerRight
        (@eqToHom (A ⥤ᵖ B) (@StrongTrans.categoryStruct A instA B instB) F F' h) G)
      (@eqToHom (A ⥤ᵖ C) (@StrongTrans.categoryStruct A instA C instC)
        (F.comp G) (F'.comp G) (congrArg (fun K : A ⥤ᵖ B => K.comp G) h)) := by
  cases h
  exact pfWhiskerRightOne F G

/-- At the reflexive equality, the complete chosen ModIso is the native
right-whiskering identity comparison, including all its naturality data. -/
theorem pfWhiskerRightEqToHom_refl (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) :
    pfWhiskerRightEqToHom (rfl : F = F) G = pfWhiskerRightOne F G :=
  rfl

/-- The forward component is the genuine identity cap of `G`, with endpoint
transport represented by heterogeneous equality when `h` is not reflexive. -/
theorem pfWhiskerRightEqToHom_hom_app {F F' : A ⥤ᵖ B} (h : F = F')
    (G : B ⥤ᵖ C) (a : A) :
    HEq
      (let K0 : A ⥤ᵖ C := F.comp G
       let K1 : A ⥤ᵖ C := F'.comp G
       let HC : Category (@StrongTrans A instA C instC K0 K1) :=
         @StrongTrans.homCategory A instA C instC K0 K1
       let eta : @StrongTrans A instA C instC K0 K1 :=
         pfWhiskerRight
           (@eqToHom (A ⥤ᵖ B) (@StrongTrans.categoryStruct A instA B instB) F F' h) G
       let theta : @StrongTrans A instA C instC K0 K1 :=
         @eqToHom (A ⥤ᵖ C) (@StrongTrans.categoryStruct A instA C instC)
           K0 K1 (congrArg (fun K : A ⥤ᵖ B => K.comp G) h)
       @StrongTrans.Modification.app A instA C instC K0 K1 eta theta
         (@StrongTrans.Hom.as A instA C instC K0 K1 eta theta
           (@Iso.hom (@StrongTrans A instA C instC K0 K1) HC eta theta
             (@pfWhiskerRightEqToHom A instA B instB C instC F F' h G))) a)
      (G.mapId (F.obj a)).hom := by
  cases h
  exact HEq.rfl

/-- The inverse component is the genuine inverse identity cap of `G`,
transported across the same equality of pseudofunctor endpoints. -/
theorem pfWhiskerRightEqToHom_inv_app {F F' : A ⥤ᵖ B} (h : F = F')
    (G : B ⥤ᵖ C) (a : A) :
    HEq
      (let K0 : A ⥤ᵖ C := F.comp G
       let K1 : A ⥤ᵖ C := F'.comp G
       let HC : Category (@StrongTrans A instA C instC K0 K1) :=
         @StrongTrans.homCategory A instA C instC K0 K1
       let eta : @StrongTrans A instA C instC K0 K1 :=
         pfWhiskerRight
           (@eqToHom (A ⥤ᵖ B) (@StrongTrans.categoryStruct A instA B instB) F F' h) G
       let theta : @StrongTrans A instA C instC K0 K1 :=
         @eqToHom (A ⥤ᵖ C) (@StrongTrans.categoryStruct A instA C instC)
           K0 K1 (congrArg (fun K : A ⥤ᵖ B => K.comp G) h)
       @StrongTrans.Modification.app A instA C instC K0 K1 theta eta
         (@StrongTrans.Hom.as A instA C instC K0 K1 theta eta
           (@Iso.inv (@StrongTrans A instA C instC K0 K1) HC eta theta
             (@pfWhiskerRightEqToHom A instA B instB C instC F F' h G))) a)
      (G.mapId (F.obj a)).inv := by
  cases h
  exact HEq.rfl

end CategoryTheory.Pseudofunctor

@[expose] public section

namespace CategoryTheory.Pseudofunctor

open Bicategory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

universe wA wB wC vA vB vC uA uB uC

variable {A : Type uA} [instA : Bicategory.{wA, vA} A]
variable {B : Type uB} [instB : Bicategory.{wB, vB} B]
variable {C : Type uC} [instC : Bicategory.{wC, vC} C]

/-- The full modification comparison for left whiskering an equality-induced
strong transformation, with the actual native category receivers. -/
def pfWhiskerLeftEqToHom (F : A ⥤ᵖ B) {G G' : B ⥤ᵖ C} (h : G = G') :
    @Iso
      (@StrongTrans A instA C instC (F.comp G) (F.comp G'))
      (@StrongTrans.homCategory A instA C instC (F.comp G) (F.comp G'))
      (pfWhiskerLeft F
        (@eqToHom (B ⥤ᵖ C) (@StrongTrans.categoryStruct B instB C instC) G G' h))
      (@eqToHom (A ⥤ᵖ C) (@StrongTrans.categoryStruct A instA C instC)
        (F.comp G) (F.comp G') (congrArg (fun K : B ⥤ᵖ C => F.comp K) h)) := by
  cases h
  exact @eqToIso
    (@StrongTrans A instA C instC (F.comp G) (F.comp G))
    (@StrongTrans.homCategory A instA C instC (F.comp G) (F.comp G))
    (pfWhiskerLeft F (StrongTrans.id G)) (StrongTrans.id (F.comp G))
    (pfWhiskerLeft_one F G)

/-- At the reflexive equality, the whole ModIso is the actual identity
modification isomorphism, including its naturality data. -/
theorem pfWhiskerLeftEqToHom_refl (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) :
    pfWhiskerLeftEqToHom F (rfl : G = G) =
      @Iso.refl
        (@StrongTrans A instA C instC (F.comp G) (F.comp G))
        (@StrongTrans.homCategory A instA C instC (F.comp G) (F.comp G))
        (StrongTrans.id (F.comp G)) :=
  rfl

/-- The forward component is the original identity two-cell on the identity
one-cell, with general endpoint transport represented by heterogeneous equality. -/
theorem pfWhiskerLeftEqToHom_hom_app (F : A ⥤ᵖ B) {G G' : B ⥤ᵖ C}
    (h : G = G') (a : A) :
    HEq
      (let K0 : A ⥤ᵖ C := F.comp G
       let K1 : A ⥤ᵖ C := F.comp G'
       let HC : Category (@StrongTrans A instA C instC K0 K1) :=
         @StrongTrans.homCategory A instA C instC K0 K1
       let eta : @StrongTrans A instA C instC K0 K1 :=
         pfWhiskerLeft F
           (@eqToHom (B ⥤ᵖ C) (@StrongTrans.categoryStruct B instB C instC) G G' h)
       let theta : @StrongTrans A instA C instC K0 K1 :=
         @eqToHom (A ⥤ᵖ C) (@StrongTrans.categoryStruct A instA C instC)
           K0 K1 (congrArg (fun K : B ⥤ᵖ C => F.comp K) h)
       @StrongTrans.Modification.app A instA C instC K0 K1 eta theta
         (@StrongTrans.Hom.as A instA C instC K0 K1 eta theta
           (@Iso.hom (@StrongTrans A instA C instC K0 K1) HC eta theta
             (@pfWhiskerLeftEqToHom A instA B instB C instC F G G' h))) a)
      (let x : C := G.obj (F.obj a)
       let i := @CategoryStruct.id C instC.toCategoryStruct x
       @CategoryStruct.id (@Quiver.Hom C instC.toCategoryStruct.toQuiver x x)
         (instC.homCategory x x).toCategoryStruct i) := by
  cases h
  exact HEq.rfl

/-- The inverse component is the same original identity two-cell; no inverse
pseudofunctor or inverse constraint is assumed. -/
theorem pfWhiskerLeftEqToHom_inv_app (F : A ⥤ᵖ B) {G G' : B ⥤ᵖ C}
    (h : G = G') (a : A) :
    HEq
      (let K0 : A ⥤ᵖ C := F.comp G
       let K1 : A ⥤ᵖ C := F.comp G'
       let HC : Category (@StrongTrans A instA C instC K0 K1) :=
         @StrongTrans.homCategory A instA C instC K0 K1
       let eta : @StrongTrans A instA C instC K0 K1 :=
         pfWhiskerLeft F
           (@eqToHom (B ⥤ᵖ C) (@StrongTrans.categoryStruct B instB C instC) G G' h)
       let theta : @StrongTrans A instA C instC K0 K1 :=
         @eqToHom (A ⥤ᵖ C) (@StrongTrans.categoryStruct A instA C instC)
           K0 K1 (congrArg (fun K : B ⥤ᵖ C => F.comp K) h)
       @StrongTrans.Modification.app A instA C instC K0 K1 theta eta
         (@StrongTrans.Hom.as A instA C instC K0 K1 theta eta
           (@Iso.inv (@StrongTrans A instA C instC K0 K1) HC eta theta
             (@pfWhiskerLeftEqToHom A instA B instB C instC F G G' h))) a)
      (let x : C := G.obj (F.obj a)
       let i := @CategoryStruct.id C instC.toCategoryStruct x
       @CategoryStruct.id (@Quiver.Hom C instC.toCategoryStruct.toQuiver x x)
         (instC.homCategory x x).toCategoryStruct i) := by
  cases h
  exact HEq.rfl

end CategoryTheory.Pseudofunctor
