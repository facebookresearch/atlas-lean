/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Category.PointedCGWH.Basic

@[expose] public section

noncomputable section

universe u v

open CategoryTheory

example (X : CGWH.{u, v}) (x : X) :
    let Y : PointedCGWH.{u, v} := Under.mk ((CGWH.pointHomEquiv X).symm x)
    Y.hom PUnit.unit = x :=
  (CGWH.pointHomEquiv X).apply_symm_apply x

example {X Y : PointedCGWH.{u, v}} (f : X ⟶ Y) :
    f.right (X.hom PUnit.unit) = Y.hom PUnit.unit :=
  ConcreteCategory.congr_hom (Under.w f) PUnit.unit
