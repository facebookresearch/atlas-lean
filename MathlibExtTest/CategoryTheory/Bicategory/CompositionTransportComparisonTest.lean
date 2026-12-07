/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.CategoryTheory.Bicategory.CompositionTransportComparison
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe u v w
open CategoryTheory
open CategoryTheory.Bicategory.CompositionTransport
example {B : Type u} [Bicategory.{w,v} B] (d e t : Data (B := B)) :
    Pseudofunctor.Icon (fixedComposite d e t) (fixedCompare d t) := compositionIcon d e t
example {B : Type u} [Bicategory.{w,v} B] (d e : Data (B := B))
    {a b : Obj d} {f g : a ⟶ b} (η : f ⟶ g) :
    (compare d e).map₂ η = η := compare_map₂ d e η
example {B : Type u} [Bicategory.{w,v} B] (d : Data (B := B)) :
    Pseudofunctor.Icon (fixedCompare d d) (fixedIdentity d) := identityIcon d
