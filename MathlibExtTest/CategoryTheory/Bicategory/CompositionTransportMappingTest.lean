/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.CategoryTheory.Bicategory.CompositionTransportMapping
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe u₁ u₂ u₃ v₁ v₂ v₃ w₁ w₂ w₃
open CategoryTheory
open CategoryTheory.Bicategory.CompositionTransport
example {B : Type u₁} [Bicategory.{w₁,v₁} B] {C : Type u₂} [Bicategory.{w₂,v₂} C]
    {D : Type u₃} [Bicategory.{w₃,v₃} D] (F : Pseudofunctor B C) (G : Pseudofunctor C D)
    (d : Data (B := B)) (e : Data (B := C)) (t : Data (B := D)) :
    (transport F d e).comp (transport G e t) = transport (F.comp G) d t :=
  transport_comp F G d e t
example {B : Type u₁} [Bicategory.{w₁,v₁} B] {C : Type u₂} [Bicategory.{w₂,v₂} C]
    (F : Pseudofunctor B C) (d d' : Data (B := B)) (e e' : Data (B := C)) :
    ((compare d d').comp (transport F d' e')).comp (compare e' e) = transport F d e :=
  transport_choice F d d' e e'
