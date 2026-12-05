/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Category.CGWH.LocalizedProductUniversalProperty

/-!
# The chosen localized binary product on the canonical CGWH weak localization

Check the genuine limit witness on arbitrary localized objects and read it back on original maps.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe u v

open CategoryTheory Limits MorphismProperty
open scoped CategoryTheory.Prod

namespace CGWHLocalizedProductUniversalPropertyTest

local notation "L" => MorphismProperty.Q CGWH.weakHomotopyEquivalences
local notation "D" => MorphismProperty.Localization CGWH.weakHomotopyEquivalences

/-- The already descended projections form a product cone for arbitrary localized objects. -/
def binaryProduct (A B : D) :
    IsLimit (BinaryFan.mk ((CGWH.localizedPointSetProductFst L).app (A, B))
      ((CGWH.localizedPointSetProductSnd L).app (A, B))) :=
  CGWH.localizedPointSetProductIsLimit L A B

example (A B : D) :
    (CGWH.localizedDiagProductAdjunction L).counit.app (A, B) =
      (((CGWH.localizedPointSetProductFst L).app (A, B),
        (CGWH.localizedPointSetProductSnd L).app (A, B)) :
        (Functor.diag D).obj ((CGWH.localizedPointSetProduct L).obj (A, B)) ⟶ (A, B)) :=
  CGWH.localizedDiagProductAdjunction_counit L A B

example {Z X Y : CGWH.{u, v}} (f : Z ⟶ X) (g : Z ⟶ Y) :
    (binaryProduct ((L).obj X) ((L).obj Y)).lift (BinaryFan.mk ((L).map f) ((L).map g)) ≫
        (CGWH.localizedPointSetProductFac L).hom.app (X, Y) =
      (L).map (Limits.prod.lift f g) :=
  CGWH.localizedPointSetPair_chart L f g

example (X : CGWH.{u, v}) :
    (CGWH.localizedDiagProductAdjunction L).unit.app ((L).obj X) =
      (L).map (Limits.prod.lift (𝟙 X) (𝟙 X)) ≫
        (CGWH.localizedPointSetProductFac L).inv.app (X, X) :=
  CGWH.localizedDiagProductAdjunction_unit_chart L X

example (A B : CGWH.LocalizedPointProductCategory (L)) :
    IsLimit (BinaryFan.mk (CGWH.localizedPointProductTensorFst L A B)
      (CGWH.localizedPointProductTensorSnd L A B)) :=
  CGWH.localizedPointProductTensorIsLimit L A B

local notation "CL" => CGWH.pointProductLocalization L

example (X Y : CGWH.{u, v}) :
    (CGWH.localizedPointProductTensorFst L ((CL).obj X) ((CL).obj Y) =
      (CGWH.localizedPointProductChart L X Y).hom ≫ (CL).map Limits.prod.fst) ∧
    (CGWH.localizedPointProductTensorSnd L ((CL).obj X) ((CL).obj Y) =
      (CGWH.localizedPointProductChart L X Y).hom ≫ (CL).map Limits.prod.snd) :=
  CGWH.localizedPointProductTensor_projections L X Y

end CGWHLocalizedProductUniversalPropertyTest
