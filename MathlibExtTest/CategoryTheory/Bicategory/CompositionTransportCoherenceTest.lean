/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.CategoryTheory.Bicategory.CompositionTransportCoherence
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe u v w
open CategoryTheory
open CategoryTheory.Bicategory.CompositionTransport
example {B : Type u} [Bicategory.{w,v} B] (d : Data (B := B))
    {a b c e t : Obj d} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ e) (i : e ⟶ t) :
    Obj.whiskerRight d (Obj.associator d f g h).hom i ≫
        (Obj.associator d f (g ≫ h) i).hom ≫ Obj.whiskerLeft d f (Obj.associator d g h i).hom =
      (Obj.associator d (f ≫ g) h i).hom ≫ (Obj.associator d f g (h ≫ i)).hom :=
  Obj.pentagon d f g h i
example {B : Type u} [Bicategory.{w,v} B] (d : Data (B := B))
    {a b c : Obj d} (f : a ⟶ b) (g : b ⟶ c) :
    (Obj.associator d f (𝟙 b) g).hom ≫ Obj.whiskerLeft d f (Obj.leftUnitor d g).hom =
      Obj.whiskerRight d (Obj.rightUnitor d f).hom g := Obj.triangle d f g
