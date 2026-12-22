/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.CategoryTheory.Monoidal.Braided.OfMultiplication
import MathlibExt.CategoryTheory.Monoidal.NonsymmetricBraidedWitness
import MathlibExt.CategoryTheory.Bicategory.DoublyDegenerate
import MathlibExtTest.CategoryTheory.Monoidal.BraidedOfMultiplicationTest
import MathlibExtTest.CategoryTheory.Monoidal.NonsymmetricBraidedWitnessTest
import MathlibExtTest.CategoryTheory.Bicategory.DoublyDegenerateTests

/-!
# Doubly degenerate and braided providers: complete import clients

These clients exercise, through ordinary imports only, every public
declaration of the three provider modules:

* `BraidedCategory.multiplicationBraiding` and `BraidedCategory.ofMultiplication`
  over an arbitrary monoidal category `C`, an arbitrary monoidal multiplication
  `M : C × C ⥤ C`, and arbitrary unit comparisons `L` and `R`; the two tensor
  compatibility laws are hypotheses of the constructor, and the braiding of the
  constructed structure is checked to be `multiplicationBraiding` by `rfl`;
* the integer-bicharacter braided category `NonsymmetricBraidedWitness.Bichar`,
  its labels, its skeletality, and its failure of symmetry;
* the class `Bicategory.DoublyDegenerate`, the monoidal structure it puts on the
  endomorphisms of its point, and its distinguished invertible two-cell `d`.

The three original test modules are imported as well, so this file names every
module of the cut. Their fixtures are private to their modules and are not
reused here. Every statement is written out in full; no new declaration is
introduced.
-/

noncomputable section

namespace CategoryTheory.DoublyDegenerateBraidedProvidersImportIntegrity

open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Prod

section OfMultiplication

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  (M : C × C ⥤ C) [M.Monoidal]
  (L : Prod.sectR (𝟙_ C) C ⋙ M ≅ 𝟭 C)
  (R : Prod.sectL C (𝟙_ C) ⋙ M ≅ 𝟭 C)

example : curriedTensor C ≅ (curriedTensor C).flip :=
  BraidedCategory.multiplicationBraiding M L R

example (X Y : C) :
    ((BraidedCategory.multiplicationBraiding M L R).hom.app X).app Y =
      (((L.app X).inv ⊗ₘ (R.app Y).inv) ≫
        Functor.LaxMonoidal.μ M (𝟙_ C, X) (Y, 𝟙_ C) ≫
        M.map (((λ_ Y).hom ×ₘ (ρ_ X).hom)) ≫
        M.map (((ρ_ Y).inv ×ₘ (λ_ X).inv)) ≫
        Functor.OplaxMonoidal.δ M (Y, 𝟙_ C) (𝟙_ C, X) ≫
        ((R.app Y).hom ⊗ₘ (L.app X).hom)) :=
  BraidedCategory.multiplicationBraiding_hom M L R X Y

variable
  (L_tensor : ∀ X Y : C,
    Functor.LaxMonoidal.μ M (𝟙_ C, X) (𝟙_ C, Y) ≫
      M.map ((λ_ (𝟙_ C)).hom ×ₘ 𝟙 (X ⊗ Y)) ≫
      (L.app (X ⊗ Y)).hom =
    (L.app X).hom ⊗ₘ (L.app Y).hom)
  (R_tensor : ∀ X Y : C,
    Functor.LaxMonoidal.μ M (X, 𝟙_ C) (Y, 𝟙_ C) ≫
      M.map (𝟙 (X ⊗ Y) ×ₘ (ρ_ (𝟙_ C)).hom) ≫
      (R.app (X ⊗ Y)).hom =
    (R.app X).hom ⊗ₘ (R.app Y).hom)

example : BraidedCategory C :=
  BraidedCategory.ofMultiplication M L R L_tensor R_tensor

example (X Y : C) :
    (BraidedCategory.ofMultiplication M L R L_tensor R_tensor).braiding X Y =
      ((BraidedCategory.multiplicationBraiding M L R).app X).app Y :=
  rfl

example (X Y : C) :
    ((BraidedCategory.ofMultiplication M L R L_tensor R_tensor).braiding X Y).hom =
      (((L.app X).inv ⊗ₘ (R.app Y).inv) ≫
        Functor.LaxMonoidal.μ M (𝟙_ C, X) (Y, 𝟙_ C) ≫
        M.map (((λ_ Y).hom ×ₘ (ρ_ X).hom)) ≫
        M.map (((ρ_ Y).inv ×ₘ (λ_ X).inv)) ≫
        Functor.OplaxMonoidal.δ M (Y, 𝟙_ C) (𝟙_ C, X) ≫
        ((R.app Y).hom ⊗ₘ (L.app X).hom)) :=
  BraidedCategory.ofMultiplication_braiding_hom M L R L_tensor R_tensor X Y

/-- The constructed structure satisfies both hexagon identities of Mathlib's
`BraidedCategory`; here they are read back from the returned instance. -/
example (X Y Z : C) :
    letI := BraidedCategory.ofMultiplication M L R L_tensor R_tensor
    (α_ X Y Z).hom ≫ (β_ X (Y ⊗ Z)).hom ≫ (α_ Y Z X).hom =
      ((β_ X Y).hom ▷ Z) ≫ (α_ Y X Z).hom ≫ (Y ◁ (β_ X Z).hom) :=
  letI := BraidedCategory.ofMultiplication M L R L_tensor R_tensor
  BraidedCategory.hexagon_forward X Y Z

example (X Y Z : C) :
    letI := BraidedCategory.ofMultiplication M L R L_tensor R_tensor
    (α_ X Y Z).inv ≫ (β_ (X ⊗ Y) Z).hom ≫ (α_ Z X Y).inv =
      (X ◁ (β_ Y Z).hom) ≫ (α_ X Z Y).inv ≫ ((β_ X Z).hom ▷ Y) :=
  letI := BraidedCategory.ofMultiplication M L R L_tensor R_tensor
  BraidedCategory.hexagon_reverse X Y Z

end OfMultiplication

section NonsymmetricWitness

open CategoryTheory.NonsymmetricBraidedWitness

example (n : ℤ) : (Bichar.mk n).val = n := Bichar_val_mk n

example : Nontrivial Bichar := obj_nontrivial

example {X Y : Bichar} (f : X ⟶ Y) : label f = f.2 := rfl

example {X Y : Bichar} (f : X ⟶ Y) : X.val = Y.val := skeletalEq f

example (X : Bichar) : label (𝟙 X) = 0 := label_id X

example {X Y Z : Bichar} (f : X ⟶ Y) (g : Y ⟶ Z) :
    label (f ≫ g) = label f + label g :=
  label_comp f g

example {X Y : Bichar} (e : X ≅ Y) : X = Y := skeletal_obj_eq_of_iso e

example (X Y : Bichar) : (X ⊗ Y).val = X.val + Y.val := rfl

example : (𝟙_ Bichar).val = 0 := rfl

example (X : Bichar) {Y₁ Y₂ : Bichar} (f : Y₁ ⟶ Y₂) : (X ◁ f).2 = f.2 :=
  whiskerLeft_snd X f

example {X₁ X₂ : Bichar} (f : X₁ ⟶ X₂) (Y : Bichar) : (f ▷ Y).2 = f.2 :=
  whiskerRight_snd f Y

example (X Y Z : Bichar) : label (α_ X Y Z).hom = 0 := rfl

example (X : Bichar) : label (λ_ X).hom = 0 ∧ label (ρ_ X).hom = 0 := ⟨rfl, rfl⟩

example (X Y : Bichar) : label (β_ X Y).hom = X.val * Y.val := label_braiding X Y

example (X Y : Bichar) : label (β_ X Y).inv = -(X.val * Y.val) :=
  label_braiding_inv X Y

example : label (β_ (Bichar.mk 2) (Bichar.mk 3)).inv = -6 := by decide

example : Nontrivial ((Bichar.mk 1) ⟶ (Bichar.mk 1)) := hom_nontrivial

example : ¬ Subsingleton ((Bichar.mk 1) ⟶ (Bichar.mk 1)) := hom_not_subsingleton

example : (β_ (Bichar.mk 1) (Bichar.mk 1)).hom ≫ (β_ (Bichar.mk 1) (Bichar.mk 1)).hom ≠
    𝟙 (Bichar.mk 1 ⊗ Bichar.mk 1) :=
  doubleBraiding_one_one_ne_id

/-- The braiding of `Bichar` is not a symmetry. -/
example : ¬ ∀ X Y : Bichar, (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) :=
  fun h => doubleBraiding_one_one_ne_id (h (Bichar.mk 1) (Bichar.mk 1))

end NonsymmetricWitness

section DoublyDegenerateBicategory

open CategoryTheory.Bicategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] [DD : DoublyDegenerate B]

example (X : B) : X = DD.pt := DD.pt_unique X

example {X Y : B} (f : X ⟶ Y) :
    f = eqToHom (DD.pt_unique X) ≫ DD.line ≫ eqToHom (DD.pt_unique Y).symm :=
  DD.line_unique f

example : DD.pt_unique DD.pt = rfl := DoublyDegenerate.pt_unique_self

example : Subsingleton B := DoublyDegenerate.instSubsingleton_obj

example (X Y : B) : Subsingleton (X ⟶ Y) := DoublyDegenerate.instSubsingleton_hom X Y

example : 𝟙 DD.pt = DD.line := DoublyDegenerate.id_eq_line

example : DD.line ≫ DD.line = DD.line := DoublyDegenerate.line_comp_line

example : DD.line = 𝟙 DD.pt ≫ 𝟙 DD.pt := DoublyDegenerate.line_eq_id_comp

example : MonoidalCategory (DD.pt ⟶ DD.pt) := DoublyDegenerate.toMonoidalCategory

example (f g : DD.pt ⟶ DD.pt) : f ⊗ g = f ≫ g := rfl

example : 𝟙_ (DD.pt ⟶ DD.pt) = 𝟙 DD.pt := rfl

example (f g h : DD.pt ⟶ DD.pt) :
    MonoidalCategory.associator f g h = Bicategory.associator f g h := rfl

example (f : DD.pt ⟶ DD.pt) :
    MonoidalCategory.leftUnitor f = Bicategory.leftUnitor f ∧
      MonoidalCategory.rightUnitor f = Bicategory.rightUnitor f :=
  ⟨rfl, rfl⟩

example (f : DD.pt ⟶ DD.pt) {g h : DD.pt ⟶ DD.pt} (η : g ⟶ h) :
    MonoidalCategory.whiskerLeft f η = Bicategory.whiskerLeft f η := rfl

example {f g : DD.pt ⟶ DD.pt} (η : f ⟶ g) (h : DD.pt ⟶ DD.pt) :
    MonoidalCategory.whiskerRight η h = Bicategory.whiskerRight η h := rfl

example : 𝟙 DD.pt ≅ DD.line := DoublyDegenerate.idToLineIso

example : (DoublyDegenerate.idToLineIso (B := B)).hom =
    eqToHom DoublyDegenerate.id_eq_line := rfl

example : DoublyDegenerate.dRaw (B := B) = (Bicategory.leftUnitor (𝟙 DD.pt)).hom := rfl

example : DoublyDegenerate.d (B := B) =
    eqToHom DoublyDegenerate.line_eq_id_comp ≫ (Bicategory.leftUnitor (𝟙 DD.pt)).hom ≫
      eqToHom DoublyDegenerate.id_eq_line :=
  rfl

example : IsIso (DoublyDegenerate.d (B := B)) := DoublyDegenerate.d_isIso

example : IsIso (DoublyDegenerate.d (B := B)) := inferInstance

end DoublyDegenerateBicategory

end CategoryTheory.DoublyDegenerateBraidedProvidersImportIntegrity
