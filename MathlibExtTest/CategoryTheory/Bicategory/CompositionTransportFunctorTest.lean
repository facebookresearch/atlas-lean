/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.CategoryTheory.Bicategory.CompositionTransportFunctor
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe u v w
open CategoryTheory
open CategoryTheory.Bicategory.CompositionTransport
example {B : Type u} [Bicategory.{w,v} B] (d : Data (B := B)) :
    Bicategory.{w,v} (Obj d) := inferInstance
example {B : Type u} [Bicategory.{w,v} B] (d : Data (B := B)) :
    Pseudofunctor B (Obj d) := lift d
example {B : Type u} [Bicategory.{w,v} B] (d : Data (B := B))
    {a b : Obj d} {f g : a ⟶ b} (η : f ⟶ g) :
    (forget d).map₂ η = η := forget_map₂ d η
