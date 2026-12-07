/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.CategoryTheory.Bicategory.CompositionTransportWhiskering
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe u v w
open CategoryTheory
open CategoryTheory.Bicategory.CompositionTransport
example {B : Type u} [Bicategory.{w,v} B] (d : Data (B := B))
    {a b c e : Obj d} (f : a ⟶ b) (g : b ⟶ c) {h h' : c ⟶ e} (η : h ⟶ h') :
    Obj.whiskerLeft d (f ≫ g) η = (Obj.associator d f g h).hom ≫
      Obj.whiskerLeft d f (Obj.whiskerLeft d g η) ≫ (Obj.associator d f g h').inv :=
  Obj.comp_whiskerLeft d f g η
