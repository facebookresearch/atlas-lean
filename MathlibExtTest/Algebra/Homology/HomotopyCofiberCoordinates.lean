/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiberCoordinates

/-!
Public use under the individual cofiber and biproduct assumptions, without
global biproduct or homology instances and without an integer index restriction.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits

universe w v u

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {ι : Type w} {c : ComplexShape ι} [DecidableRel c.Rel]
  {F G : HomologicalComplex C c} (φ : F ⟶ G)
  [HomologicalComplex.HasHomotopyCofiber φ]
  (i j k : ι) (hij : c.Rel i j) (hjk : c.Rel j k)
  [HasBinaryBiproduct (F.X j) (G.X i)] [HasBinaryBiproduct (F.X k) (G.X j)]

example :
    (HomologicalComplex.homotopyCofiber.XIsoBiprod φ i j hij).inv ≫
        (HomologicalComplex.homotopyCofiber φ).d i j ≫
        (HomologicalComplex.homotopyCofiber.XIsoBiprod φ j k hjk).hom =
      biprod.desc (biprod.lift (-F.d j k) (φ.f j)) (biprod.lift 0 (G.d i j)) :=
  HomologicalComplex.homotopyCofiber.XIsoBiprod_inv_d_hom φ i j k hij hjk
