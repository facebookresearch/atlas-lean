/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.CategoryTheory.Tricategory.Gray.StrictFunctor.OfStrictPseudofunctor
import MathlibExt.CategoryTheory.Tricategory.Gray.Cubical.Pseudofunctor
import MathlibExt.CategoryTheory.Tricategory.Gray.Cubical.Inclusions

/-!
# Ordinary clients of the cubical-functor extensions

Plain-import probes of the public API: the conversion of a native strict
pseudofunctor into a prescribed-object strict functor, the cartesian prelax
functor of a cubical functor with its ordered axis edges, its identity
comparison and its two unit laws, and the fixed-axis strict inclusions reached
through the re-exporting facade.
-/

open CategoryTheory CategoryTheory.Bicategory Category

universe wA vA uA wB vB uB wC vC uC

section StrictConversion

variable {A : Type uA} [Bicategory.{wA, vA} A] {C : Type uC} [Bicategory.{wC, vC} C]

/-- The conversion keeps the object map of the native strict pseudofunctor. -/
example (F : StrictPseudofunctor A C) : Gray.StrictFunctor A C F.obj :=
  Gray.StrictFunctor.ofStrictPseudofunctor F

/-- Both cell maps are retained exactly. -/
example (F : StrictPseudofunctor A C) {a b : A} (f : a ⟶ b) :
    (Gray.StrictFunctor.ofStrictPseudofunctor F).map f = F.map f :=
  Gray.StrictFunctor.ofStrictPseudofunctor_map F f

example [Bicategory.Strict A] [Bicategory.Strict C] {obj : A → C}
    (F : Gray.StrictFunctor A C obj) :
    Gray.StrictFunctor.ofStrictPseudofunctor F.toStrictPseudofunctor = F :=
  Gray.StrictFunctor.ofStrictPseudofunctor_toStrictPseudofunctor F

end StrictConversion

section CartesianPrelax

variable {A : Type uA} [Bicategory.{wA, vA} A] [Bicategory.Strict A]
  {B : Type uB} [Bicategory.{wB, vB} B] [Bicategory.Strict B]
  {C : Type uC} [Bicategory.{wC, vC} C] [Bicategory.Strict C]
  {obj : A → B → C}

/-- The cartesian prelax functor on the product bicategory. -/
example (F : Gray.CubicalData A B C obj) : PrelaxFunctor (A × B) C := F.productPrelax

/-- Its one-cell map takes the second-variable edge first and the
first-variable edge second. -/
example (F : Gray.CubicalData A B C obj) {p q : A × B} (f : p ⟶ q) :
    F.productMap f = (F.right p.1).map f.2 ≫ (F.left q.2).map f.1 := rfl

/-- The identity comparison of the prelax data. -/
example (F : Gray.CubicalData A B C obj) (p : A × B) :
    F.productMap (𝟙 p) ≅ 𝟙 (obj p.1 p.2) :=
  F.productMapId p

/-- The left unit law, on a cubical functor. -/
example (F : Gray.CubicalData A B C obj) (hF : Gray.IsCubical F) {p q : A × B} (f : p ⟶ q) :
    F.productMap₂ (λ_ f).hom =
      (F.productMapComp (𝟙 p) f).hom ≫
        (F.productMapId p).hom ▷ F.productMap f ≫ (λ_ (F.productMap f)).hom :=
  F.productMap₂_left_unitor f hF

/-- The right unit law, on the same data. -/
example (F : Gray.CubicalData A B C obj) (hF : Gray.IsCubical F) {p q : A × B} (f : p ⟶ q) :
    F.productMap₂ (ρ_ f).hom =
      (F.productMapComp f (𝟙 q)).hom ≫
        F.productMap f ◁ (F.productMapId q).hom ≫ (ρ_ (F.productMap f)).hom :=
  F.productMap₂_right_unitor f hF

end CartesianPrelax

section FixedAxisInclusions

variable {A : Type uA} [Bicategory.{wA, vA} A] {B : Type uB} [Bicategory.{wB, vB} B]

/-- Both fixed-axis strict inclusions are reached through the facade import alone. -/
example [Bicategory.Strict B] (b : B) : StrictPseudofunctor A (A × B) :=
  Bicategory.Prod.sectLStrict b

example [Bicategory.Strict A] (a : A) : StrictPseudofunctor B (A × B) :=
  Bicategory.Prod.sectRStrict a

end FixedAxisInclusions
