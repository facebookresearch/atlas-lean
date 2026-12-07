/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.CategoryTheory.Bicategory.CompositionTransport
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe u v w
open CategoryTheory
example {B : Type u} [Bicategory.{w,v} B]
    (d : Bicategory.CompositionTransport.Data (B := B)) :
    Type u := Bicategory.CompositionTransport.Obj d
