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

public import Mathlib.CategoryTheory.Bicategory.Basic

/-!
# Seven given isomorphisms in their original left-associated order

This generic bicategory comparison composes the seven supplied isomorphisms
without changing their factor order or selected forward and inverse cells.
-/

@[expose] public section

namespace CategoryTheory.Bicategory

open CategoryTheory Category Bicategory

universe wD vD uD

/-- Compose seven given point Isos with the same left-associated factor order. -/
def compSevenIso
    {D : Type uD} [Bicategory.{wD, vD} D] {a0 a1 a2 a3 a4 a5 a6 a7 : D}
    {f1 g1 : a0 ⟶ a1} {f2 g2 : a1 ⟶ a2} {f3 g3 : a2 ⟶ a3}
    {f4 g4 : a3 ⟶ a4} {f5 g5 : a4 ⟶ a5} {f6 g6 : a5 ⟶ a6}
    {f7 g7 : a6 ⟶ a7}
    (e1 : f1 ≅ g1) (e2 : f2 ≅ g2) (e3 : f3 ≅ g3) (e4 : f4 ≅ g4)
    (e5 : f5 ≅ g5) (e6 : f6 ≅ g6) (e7 : f7 ≅ g7) :
    (((((f1 ≫ f2) ≫ f3) ≫ f4) ≫ f5) ≫ f6) ≫ f7 ≅
      (((((g1 ≫ g2) ≫ g3) ≫ g4) ≫ g5) ≫ g6) ≫ g7 := by
  let j12 := whiskerRightIso e1 f2 ≪≫ whiskerLeftIso g1 e2
  let j123 := whiskerRightIso j12 f3 ≪≫ whiskerLeftIso (g1 ≫ g2) e3
  let j1234 := whiskerRightIso j123 f4 ≪≫ whiskerLeftIso ((g1 ≫ g2) ≫ g3) e4
  let j12345 := whiskerRightIso j1234 f5 ≪≫ whiskerLeftIso (((g1 ≫ g2) ≫ g3) ≫ g4) e5
  let j123456 := whiskerRightIso j12345 f6 ≪≫
    whiskerLeftIso ((((g1 ≫ g2) ≫ g3) ≫ g4) ≫ g5) e6
  exact whiskerRightIso j123456 f7 ≪≫
    whiskerLeftIso (((((g1 ≫ g2) ≫ g3) ≫ g4) ≫ g5) ≫ g6) e7

end CategoryTheory.Bicategory
