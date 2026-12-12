/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.CategoryTheory.Bicategory.CompositionTransportNaturality
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe u v w
open CategoryTheory
example {B : Type u} [Bicategory.{w,v} B] (d : Bicategory.CompositionTransport.Data (B := B))
    (a b c e : Bicategory.CompositionTransport.Obj d) :
    (d.composition a.value b.value c.value).prod (𝟭 (c ⟶ e)) ⋙ d.composition a.value c.value e.value ≅
    CategoryTheory.prod.associator (a ⟶ b) (b ⟶ c) (c ⟶ e) ⋙
      (𝟭 (a ⟶ b)).prod (d.composition b.value c.value e.value) ⋙ d.composition a.value b.value e.value :=
  Bicategory.CompositionTransport.Obj.associatorNatIso d a b c e
