/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.Sites.SheafificationUnit

/-!
# Consumers of general large-universe sheafification units

The site is arbitrary, with independent object/arrow/value universes. No
subcanonicity or trivial-cover hypothesis is assumed.
-/

noncomputable section

open CategoryTheory Opposite

universe u v w

namespace MathlibExtTest.CategoryTheory.Sites.SheafificationUnitTests

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  (P : Cᵒᵖ ⥤ Type (max u v w))

example (X : C) (s : (J.plusObj P).obj (op X)) :
    Presheaf.imageSieve (J.toPlus P) s ∈ J X := by
  let _ : Presheaf.IsLocallySurjective J (J.toPlus P) :=
    Presheaf.isLocallySurjective_toPlus_large P
  exact Presheaf.imageSieve_mem J (J.toPlus P) s

example (X : C) (x y : P.obj (op X))
    (h : (J.toPlus P).app (op X) x = (J.toPlus P).app (op X) y) :
    Presheaf.equalizerSieve (F := P) x y ∈ J X := by
  let _ : Presheaf.IsLocallyInjective J (J.toPlus P) :=
    Presheaf.isLocallyInjective_toPlus_large P
  exact Presheaf.equalizerSieve_mem J (J.toPlus P) x y h

example (X : C) (x y : P.obj (op X))
    (h : (J.toSheafify P).app (op X) x = (J.toSheafify P).app (op X) y) :
    Presheaf.equalizerSieve (F := P) x y ∈ J X := by
  let _ : Presheaf.IsLocallyInjective J (J.toSheafify P) :=
    Presheaf.isLocallyInjective_toConcreteSheafify_large P
  exact Presheaf.equalizerSieve_mem J (J.toSheafify P) x y h

example (X : C) (s : (J.sheafify P).obj (op X)) :
    Presheaf.imageSieve (J.toSheafify P) s ∈ J X := by
  let _ : Presheaf.IsLocallySurjective J (J.toSheafify P) :=
    Presheaf.isLocallySurjective_toConcreteSheafify_large P
  exact Presheaf.imageSieve_mem J (J.toSheafify P) s

example [HasWeakSheafify J (Type (max u v w))]
    (X : C) (s : (CategoryTheory.sheafify J P).obj (op X)) :
    Presheaf.imageSieve (CategoryTheory.toSheafify J P) s ∈ J X := by
  let _ : Presheaf.IsLocallySurjective J (CategoryTheory.toSheafify J P) :=
    Presheaf.isLocallySurjective_toAbstractSheafify_large P
  exact Presheaf.imageSieve_mem J (CategoryTheory.toSheafify J P) s

end MathlibExtTest.CategoryTheory.Sites.SheafificationUnitTests
