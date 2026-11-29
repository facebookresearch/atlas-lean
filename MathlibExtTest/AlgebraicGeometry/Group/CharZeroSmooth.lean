/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.Group.CharZeroSmooth

/-!
# Tests for smoothness of group schemes in characteristic zero
-/

@[expose] public section

namespace MathlibExtTest.AlgebraicGeometry.Group.CharZeroSmooth

open _root_.AlgebraicGeometry CategoryTheory

/-- A group scheme of finite type over `ℚ` is smooth. -/
example {G : Scheme.{0}} (g : G ⟶ Spec (CommRingCat.of ℚ)) [LocallyOfFiniteType g]
    [GrpObj (Over.mk g)] : Smooth g :=
  smooth_of_grpObj_of_charZero ℚ g

end MathlibExtTest.AlgebraicGeometry.Group.CharZeroSmooth
