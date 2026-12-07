/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.CategoryTheory.Bicategory.CompositionTransportAdjunction
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe u v w
open CategoryTheory
open CategoryTheory.Bicategory.CompositionTransport
example {B : Type u} [Bicategory.{w,v} B] (d e t : Data (B := B))
    {a b : Obj d} {f : a ⟶ b} {g : b ⟶ a} (adj : Bicategory.Adjunction f g) :
    changeAdjunction e t (changeAdjunction d e adj) = changeAdjunction d t adj :=
  changeAdjunction_trans d e t adj
example {B : Type u} [Bicategory.{w,v} B] (d e : Data (B := B)) (r s : Route d e)
    {a b : Obj d} {f : a ⟶ b} {g : b ⟶ a} (adj : Bicategory.Adjunction f g) :
    HEq (r.mapAdjunction adj) (s.mapAdjunction adj) := Route.mapAdjunction_independent r s adj
