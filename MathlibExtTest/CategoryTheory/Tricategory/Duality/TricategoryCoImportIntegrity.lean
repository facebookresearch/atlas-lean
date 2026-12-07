/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.CategoryTheory.Tricategory.Duality.Co.UnitLeftNormalForm

/-!
# Import checks for tricategorical `Co`

The dual fixes 1- and 2-cells and reverses 3-cells without exchanging left and
right. The structural readbacks are tested under a cells parent; the equality
of the two axiom pastings is tested separately under a tricategory parent.
-/

namespace CategoryTheory.TriDual.CoImportIntegrity

open Bicategory TricategoryStruct TricategoryData TricategoryCells TriDual
open scoped Pseudofunctor.StrongTrans

universe x w v u x' w' v' u'

section Structure

variable {B : Type u} [TricategoryStruct.{x, w, v, u} B] {a b c d : B}

example : TricategoryStruct.{x, w, v, u} (Co B) := Co.tricategoryStruct

example : (Co.of a ⟶ Co.of b) = (a ⟶ b) := rfl

example (f g : a ⟶ b) : ((f : Co.of a ⟶ Co.of b) ⟶ (g : Co.of a ⟶ Co.of b)) =
    (f ⟶ g) := rfl

example {f g : a ⟶ b} (η θ : f ⟶ g) :
    @Quiver.Hom (f ⟶ g)
      (@CategoryTheory.Co.homCategory ((a : B) ⟶ b) _ f g).toCategoryStruct.toQuiver η θ =
    (θ ⟶ η) := rfl

example (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) :
    whiskerLeft₂ (B := Co B) f η = whiskerLeft₂ (B := B) f η := rfl

example {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) :
    whiskerRight₂ (B := Co B) η h = whiskerRight₂ (B := B) η h := rfl

example : unitL (B := Co B) (Co.of a) (Co.of b) = Pseudofunctor.co (unitL (B := B) a b) :=
  Co.unitL_co

example : unitR (B := Co B) (Co.of a) (Co.of b) = Pseudofunctor.co (unitR (B := B) a b) :=
  Co.unitR_co

example : compL (B := Co B) (Co.of a) (Co.of b) (Co.of c) (Co.of d) =
    Pseudofunctor.co (compL (B := B) a b c d) := Co.compL_co

example : compR (B := Co B) (Co.of a) (Co.of b) (Co.of c) (Co.of d) =
    Pseudofunctor.co (compR (B := B) a b c d) := Co.compR_co

end Structure

section Cells

variable {B : Type u} [TricategoryCells.{x, w, v, u} B] {a b c d e : B}

noncomputable example : TricategoryCells.{x, w, v, u} (Co B) := Co.tricategoryCells

example (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (i : d ⟶ e) :
    (Co.pentagonatorCo (B := B) (Co.of f) (Co.of g) (Co.of h) (Co.of i)).hom =
      (TricategoryCells.pentagonator (B := B) f g h i).inv := rfl

example (f : a ⟶ b) (g : b ⟶ c) :
    (Co.unitorCo (B := B) (Co.of f) (Co.of g)).inv =
      (TricategoryCells.unitor (B := B) f g).hom := rfl

example (f : a ⟶ b) (g : b ⟶ c) :
    (Co.leftUnitorCompCo (B := B) (Co.of f) (Co.of g)).hom =
      (TricategoryCells.leftUnitorComp (B := B) f g).inv := rfl

example (f : a ⟶ b) (g : b ⟶ c) :
    (Co.rightUnitorCompCo (B := B) (Co.of f) (Co.of g)).hom =
      (TricategoryCells.rightUnitorComp (B := B) f g).inv := rfl

example (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    Co.unit₂LeftTerminalIso' f g h =
      whiskerLeftIso (α_ₜ f g h) (unitor f (g ≫ h)) ≪≫ ρ_ (α_ₜ f g h) :=
  Co.unit₂LeftTerminalIso'_eq f g h

example (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    let p := (rUnit₂Inv f ▷ₜ g) ▷ₜ h
    let q := α_ₜ f (𝟙 b) g ▷ₜ h
    let r := (f ◁ₜ lUnit₂ g) ▷ₜ h
    let alpha := α_ₜ f g h
    let pack := whiskerLeftIso p (α_ q r alpha).symm ≪≫ (α_ p (q ≫ r) alpha).symm
    Co.unit₂RightIso' f g h =
      pack ≪≫ whiskerRightIso (unitorWhiskerRight f g h) alpha ≪≫ λ_ alpha :=
  Co.unit₂RightIso'_eq f g h

#check Co.unit₂LeftIso'_eq

end Cells

section RightPentagon

variable {B : Type u'} [TricategoryCells.{x', w', v', u'} B] {a b c d e z : B}

example (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (i : d ⟶ e) (j : e ⟶ z) :
    let p := assoc₂ (f ≫ g) h i ▷ₜ j
    let U := assoc₂ f g (h ≫ i) ▷ₜ j
    let V := assoc₂ f (g ≫ (h ≫ i)) j
    let W := f ◁ₜ assoc₂ g (h ≫ i) j
    let chi := f ◁ₜ (g ◁ₜ assoc₂ h i j)
    Co.k5RightJoin12Iso' f g h i j =
      (α_ p U (V ≫ (W ≫ chi))) ≪≫
        whiskerLeftIso p
          (whiskerLeftIso U (α_ V W chi).symm ≪≫ (α_ U (V ≫ W) chi).symm) :=
  Co.k5RightJoin12Iso'_eq f g h i j

#check Co.k5RightEntryIso'_eq
#check Co.k5RightJoin23Iso'_eq
#check Co.k5RightJoin34Iso'_eq
#check Co.k5RightTerminalIso'_eq

end RightPentagon

section Tricategory

variable {B : Type u} [Tricategory.{x, w, v, u} B] {a b c d e z : B}

noncomputable example : Tricategory.{x, w, v, u} (Co B) := Co.tricategory

example (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (i : d ⟶ e) (j : e ⟶ z) :
    Co.k5LeftIso' f g h i j = Co.k5RightIso' f g h i j := Co.k5Iso f g h i j

example (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    Co.unit₂LeftIso' f g h = Co.unit₂RightIso' f g h := Co.unit₂Iso f g h

example (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    Co.unit₃LeftIso' f g h = Co.unit₃RightIso' f g h := Co.unit₃Iso f g h

end Tricategory

end CategoryTheory.TriDual.CoImportIntegrity
