/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.CategoryTheory.Bicategory.CompositionTransportLiftAdjunction

/-!
# Independent-universe clients of the whole lifted-adjunction comparison

The object, one-cell and two-cell universes are independent. Three actual
composition choices retain the same original asymmetric adjunction,
including its unit and counit, along both the direct and two-step routes.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe u v w

open CategoryTheory CategoryTheory.Bicategory
open CategoryTheory.Bicategory.CompositionTransport

namespace MathlibExtTest.CompositionTransportLiftAdjunction

variable {B : Type (u + 7)} [Bicategory.{w + 11, v + 13} B]
  (d e t : Data (B := B)) {a b : B} {f : a ⟶ b} {g : b ⟶ a} (adj : Bicategory.Adjunction f g)

example : ((lift d).mapAdjunction adj).unit = adj.unit ≫ (d.comparison a b a).hom.app (f, g) :=
  lift_mapAdjunction_unit d adj

example : ((lift d).mapAdjunction adj).counit = (d.comparison b a b).inv.app (g, f) ≫ adj.counit :=
  lift_mapAdjunction_counit d adj

example : changeAdjunction e t (changeAdjunction d e ((lift d).mapAdjunction adj)) =
    (lift t).mapAdjunction adj :=
  (changeAdjunction_trans d e t ((lift d).mapAdjunction adj)).trans (changeAdjunction_lift d t adj)

end MathlibExtTest.CompositionTransportLiftAdjunction
