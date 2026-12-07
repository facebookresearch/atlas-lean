/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.StrictThreeCategory.CounitCentrality

/-!
# Comparisons of the strict conjugated interchange word

For a strict 3-category `C` with an endomorphism `f : a ⟶ a`:

* the padded conjugated interchange word and its bundled isomorphism agree on
  homs,
* the unit-padded middle interchange is an equality morphism and its
  isomorphism has that word as its hom,
* the monoidal tensor of 3-cells on an endomorphism hom is the strict
  horizontal composite,
* and, under the original square adjunction, the unit-padded conjugated word
  isomorphism is the canonical identity-end braiding.
-/

open CategoryTheory
open CategoryTheory.Category CategoryTheory.Bicategory CategoryTheory.Pseudofunctor
open CategoryTheory.MonoidalCategory
open CategoryTheory.StrictThreeCategory
open CategoryTheory.TricategoryStruct CategoryTheory.TricategoryData
open CategoryTheory.Bicategory.EndConjugation
open scoped Bicategory Pseudofunctor.StrongTrans TricategoryCells CategoryTheory.Prod

namespace MathlibExtTest.StrictThreeCategory.ConjugatedInterchangeCounitCentrality

universe uC vC wC xC

section Word

variable (C : StrictThreeCategory.{uC, vC, wC, xC})
  {a : C.Obj} {f : C.One a a}

example (d : (C.idOne a : C.One a a) ≌ C.compOne f f)
    (E X Y : C.Two f f) (e : E ≅ C.idTwo f) :
    (strictConjugatedInterchangeWordIso C d E X Y e).hom =
      strictConjugatedInterchangeWord C d E X Y e :=
  strictConjugatedInterchangeWordIso_hom C d E X Y e

end Word

section UnitMiddle

variable (C : StrictThreeCategory.{uC, vC, wC, xC})
  {a : C.Obj} {f : C.One a a}

example (X Y : C.Two f f) :
    IsEqualityMorphism (strictUnitInterchangeMiddle C X Y) :=
  CounitCentrality.unitInterchangeMiddle_isEqHom C X Y

example (X Y : C.Two f f) :
    (CounitCentrality.unitInterchangeMiddleIso C X Y).hom =
      strictUnitInterchangeMiddle C X Y :=
  CounitCentrality.unitInterchangeMiddleIso_hom C X Y

end UnitMiddle

section Tensor

variable (C : StrictThreeCategory.{uC, vC, wC, xC})

example {a b : StrictThreeCategory.AsTricategory C} {f : a ⟶ b}
    {X₁ Y₁ X₂ Y₂ : f ⟶ f} (α : X₁ ⟶ Y₁) (β : X₂ ⟶ Y₂) :
    α ⊗ₘ β = C.compThreeOne α β :=
  CounitCentrality.strictEndMonoidal_tensorHom_eq_compThreeOne C α β

end Tensor

section Braiding

variable (C : StrictThreeCategory.{uC, vC, wC, xC})
  {a : C.Obj} {f : C.One a a}

example (e : (C.idOne a : C.One a a) ≌ f) (X Y : C.Two f f) :
    let square := CounitCentrality.strictSquareEquivalence C e
    let U := C.compTwoZero (C.idTwo f) X
    let V := C.compTwoZero Y (C.idTwo f)
    let J := conjugationFunctor square.symm
    conjugationWordIso square U V V U
        (CounitCentrality.unitInterchangeMiddleIso C X Y) =
      StrictThreeCategory.identityEndBraiding C a (J.obj U) (J.obj V) :=
  CounitCentrality.strictSquareConjugationWordIso_eq_braiding C e X Y

end Braiding

end MathlibExtTest.StrictThreeCategory.ConjugatedInterchangeCounitCentrality
