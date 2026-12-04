/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.OriginalICellApproximation

@[expose] public section

noncomputable section

universe w u v

open CategoryTheory HomotopicalAlgebra HomotopicalAlgebra.OriginalICellApproximation

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {κ : Cardinal.{w}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  (d : CofibrantGenerationData C κ) (p : Arrow C)

example : ((toOriginal d).app p).left ≫ p.hom =
    ((cellApproximation d).obj p).hom ≫ ((toOriginal d).app p).right :=
  Arrow.w ((toOriginal d).app p)

example {Z : C} (f : p.right ⟶ Z) :
    ((toOriginal d).app p).left ≫ p.hom ≫ f =
      ((cellApproximation d).obj p).hom ≫ ((toOriginal d).app p).right ≫ f :=
  Arrow.w_assoc ((toOriginal d).app p) f

example : ((cellApproximation d).obj p).left =
    (CofibrantReplacementData.fromGeneration d).Q.obj p.left := by
  simp

example :
    letI : d.I.IsCardinalForSmallObjectArgument κ := d.I_smallObject
    ((cellApproximation d).obj p).right = SmallObject.obj d.I κ
      ((CofibrantReplacementData.fromGeneration d).Q.map p.hom) := by
  simp only [cellApproximation_right]

example :
    letI : d.I.IsCardinalForSmallObjectArgument κ := d.I_smallObject
    ((cellApproximation d).obj p).hom = SmallObject.ιObj d.I κ
      ((CofibrantReplacementData.fromGeneration d).Q.map p.hom) := by
  exact cellApproximation_hom d p

example {a b : Arrow C} (φ : a ⟶ b) :
    ((cellApproximation d).map φ).left =
      (CofibrantReplacementData.fromGeneration d).Q.map φ.left := by
  simp

example {a b : Arrow C} (φ : a ⟶ b) :
    letI : d.I.IsCardinalForSmallObjectArgument κ := d.I_smallObject
    ((cellApproximation d).map φ).right = SmallObject.objMap d.I κ
      ((CofibrantReplacementData.fromGeneration d).Q.mapArrow.map φ) := by
  exact cellApproximation_map_right d φ

example : ((toOriginal d).app p).left =
    (CofibrantReplacementData.fromGeneration d).q.app p.left := by
  simp

example : ((toOriginal d).app p).right =
    d.cofibrantFactorizationData.p.app
      ((CofibrantReplacementData.fromGeneration d).Q.mapArrow.obj p) ≫
        (CofibrantReplacementData.fromGeneration d).q.app p.right := by
  simp only [toOriginal_right]
  rfl

example : ((cellApproximation d).obj p).right = d.cofibrantFactorizationData.Z.obj
    ((CofibrantReplacementData.fromGeneration d).Q.mapArrow.obj p) := by
  simp

example {a b : Arrow C} (φ : a ⟶ b) :
    ((cellApproximation d).map φ).right = d.cofibrantFactorizationData.Z.map
      ((CofibrantReplacementData.fromGeneration d).Q.mapArrow.map φ) := by
  simp

-- The component simp lemmas must expose the two factors in the same vocabulary.
example : ((cellApproximation d).obj p).hom ≫ ((toOriginal d).app p).right =
    (CofibrantReplacementData.fromGeneration d).q.app p.left ≫ p.hom := by
  simp
