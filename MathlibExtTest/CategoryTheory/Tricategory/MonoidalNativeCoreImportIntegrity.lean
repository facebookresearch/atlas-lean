/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.CategoryTheory.Bicategory.Monoidal
import MathlibExt.CategoryTheory.Tricategory.Basic
import MathlibExtTest.CategoryTheory.Bicategory.MonoidalTests
import MathlibExtTest.CategoryTheory.Tricategory.BasicTests
import MathlibExtTest.CategoryTheory.Tricategory.Fixtures
import MathlibExtTest.CategoryTheory.Tricategory.WhiskeringComparisonTests

/-!
# Complete native monoidal and tricategory core consumers

The entire original four-stage native records and their chosen weak
comparisons are imported with the complete four original clients. Generic
tricategory objects and their three cell universes stay independent. The
six-object K5 word and both full unit diagrams retain their actual source
and target one-cells. This interface consumes given native structures;
conversion from an arbitrary weak source presentation is separate.
-/

noncomputable section

namespace CategoryTheory.MonoidalNativeCoreImportIntegrity

open Category Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans

universe x w v u wM vM uM

#check MonoidalBicategoryStruct
#check MonoidalBicategoryData
#check MonoidalBicategoryCells
#check MonoidalBicategory
#check MonoidalBicategoryStruct.mk
#check MonoidalBicategoryData.mk
#check MonoidalBicategoryCells.mk
#check MonoidalBicategory.mk
#check TricategoryStruct
#check TricategoryData
#check TricategoryCells
#check Tricategory
#check TricategoryStruct.mk
#check TricategoryData.mk
#check TricategoryCells.mk
#check Tricategory.mk

section MonoidalData

variable {M : Type uM} [Bicategory.{wM, vM} M] [MonoidalBicategoryData.{wM, vM, uM} M]

example : Bicategory.Equivalence (MonoidalBicategoryStruct.compL M)
    (MonoidalBicategoryStruct.compR M) := MonoidalBicategoryData.assoc

example : Bicategory.Equivalence (MonoidalBicategoryStruct.unitL M) (Pseudofunctor.id M) :=
  MonoidalBicategoryData.lUnitor

example : Bicategory.Equivalence (MonoidalBicategoryStruct.unitR M) (Pseudofunctor.id M) :=
  MonoidalBicategoryData.rUnitor

example (f : M) : MonoidalBicategoryStruct.ten MonoidalBicategoryStruct.tensorUnit f ⟶ f :=
  MonoidalBicategoryData.l₂ f

example (f : M) : f ⟶ MonoidalBicategoryStruct.ten MonoidalBicategoryStruct.tensorUnit f :=
  MonoidalBicategoryData.l₂i f

example (f : M) : MonoidalBicategoryStruct.ten f MonoidalBicategoryStruct.tensorUnit ⟶ f :=
  MonoidalBicategoryData.r₂ f

example (f : M) : f ⟶ MonoidalBicategoryStruct.ten f MonoidalBicategoryStruct.tensorUnit :=
  MonoidalBicategoryData.r₂i f

end MonoidalData

section MonoidalLaws

variable {M : Type uM} [Bicategory.{wM, vM} M] [MonoidalBicategory.{wM, vM, uM} M]

example (f g h i : M) : MonoidalBicategoryData.pentSrc f g h i ≅
    MonoidalBicategoryData.pentTgt f g h i := MonoidalBicategoryCells.pentagonator f g h i

example (f g h i j : M) : MonoidalBicategoryCells.k5Left f g h i j =
    MonoidalBicategoryCells.k5Right f g h i j := MonoidalBicategory.k5 f g h i j

example (f g h : M) : MonoidalBicategoryCells.unit₂Left f g h =
    MonoidalBicategoryCells.unit₂Right f g h := MonoidalBicategory.unit_left f g h

example (f g h : M) : MonoidalBicategoryCells.unit₃Left f g h =
    MonoidalBicategoryCells.unit₃Right f g h := MonoidalBicategory.unit_right f g h

end MonoidalLaws

section TricategoryData

variable {T : Type u} [TricategoryData.{x, w, v, u} T] {a b c d : T}

example : Bicategory.Equivalence (TricategoryStruct.compL a b c d)
    (TricategoryStruct.compR a b c d) := TricategoryData.associator

example : Bicategory.Equivalence (TricategoryStruct.unitL a b)
    (Pseudofunctor.id (a ⟶ b)) := TricategoryData.leftUnitor

example : Bicategory.Equivalence (TricategoryStruct.unitR a b)
    (Pseudofunctor.id (a ⟶ b)) := TricategoryData.rightUnitor

example (f : a ⟶ b) : 𝟙 a ≫ f ⟶ f := TricategoryData.lUnit₂ f
example (f : a ⟶ b) : f ⟶ 𝟙 a ≫ f := TricategoryData.lUnit₂Inv f
example (f : a ⟶ b) : f ≫ 𝟙 b ⟶ f := TricategoryData.rUnit₂ f
example (f : a ⟶ b) : f ⟶ f ≫ 𝟙 b := TricategoryData.rUnit₂Inv f

end TricategoryData

section TricategoryLaws

variable {T : Type u} [Tricategory.{x, w, v, u} T] {a b c d e z : T}

example (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (i : d ⟶ e) (j : e ⟶ z) :
    (((f ≫ g) ≫ h) ≫ i) ≫ j ⟶ f ≫ (g ≫ (h ≫ (i ≫ j))) :=
  TricategoryCells.k5Src f g h i j

example (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (i : d ⟶ e) (j : e ⟶ z) :
    TricategoryCells.k5Left f g h i j = TricategoryCells.k5Right f g h i j :=
  Tricategory.k5 f g h i j

example (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    TricategoryCells.unit₂Left f g h = TricategoryCells.unit₂Right f g h :=
  Tricategory.unit_left f g h

example (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    TricategoryCells.unit₃Left f g h = TricategoryCells.unit₃Right f g h :=
  Tricategory.unit_right f g h

end TricategoryLaws

section OriginalComparisons

variable {T : Type u} [TricategoryStruct.{x, w, v, u} T] {a b c : T}

example (f : a ⟶ b) (p : b ⟶ c) :
    (TricategoryStruct.whiskerLeftId f p).hom = ((TricategoryStruct.preComp f c).mapId p).hom :=
  CategoryTheory.preComp_mapId_hom (B := T) (a := a) (b := b) (f := f) (c := c) (g := p)

example (f : a ⟶ b) (p : b ⟶ c) :
    (TricategoryStruct.whiskerLeftId f p).inv = ((TricategoryStruct.preComp f c).mapId p).inv :=
  CategoryTheory.preComp_mapId_inv (B := T) (a := a) (b := b) (f := f) (c := c) (g := p)

example {p q r : a ⟶ b} (η : p ⟶ q) (θ : q ⟶ r) (h : b ⟶ c) :
    (TricategoryStruct.whiskerRightComp η θ h).hom =
      ((TricategoryStruct.postComp a h).mapComp η θ).hom :=
  CategoryTheory.postComp_mapComp_hom (B := T) (b := b) (c := c)
    (a := a) (h := h) (f := p) (g := q) (k := r) (u := η) (v := θ)

example {p q r : a ⟶ b} (η : p ⟶ q) (θ : q ⟶ r) (h : b ⟶ c) :
    (TricategoryStruct.whiskerRightComp η θ h).inv =
      ((TricategoryStruct.postComp a h).mapComp η θ).inv :=
  CategoryTheory.postComp_mapComp_inv (B := T) (b := b) (c := c)
    (a := a) (h := h) (f := p) (g := q) (k := r) (u := η) (v := θ)

end OriginalComparisons

example : Tricategory CategoryTheory.Tricategory.Fixtures.T0 := inferInstance

end CategoryTheory.MonoidalNativeCoreImportIntegrity

end
