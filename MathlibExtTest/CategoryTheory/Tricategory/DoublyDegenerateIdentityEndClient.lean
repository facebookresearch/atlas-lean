/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Tricategory.DoublyDegenerate.IdentityEndMonoidal

/-! A client using the monoidal transport on arbitrary 3-cells. -/

namespace CategoryTheory.Tricategory.DoublyDegenerateClient

open DoublyDegenerate MonoidalCategory

universe x w v u

variable {B : Type u} [Tricategory.{x, w, v, u} B]
  [DD : DoublyDegenerate.{x, w, v, u} B]

example {a b : B} (f : a ⟶ b) : TricategoryStruct.IsInternalBiequivalence f :=
  DoublyDegenerate.isInternalBiequivalence f

/-- The tensor comparison of the line-to-identity bridge is an isomorphism. -/
private def tensorComparison (X Y : DD.End2) :
    endToId.obj X ⊗ endToId.obj Y ≅ endToId.obj (X ⊗ Y) :=
  Functor.Monoidal.μIso (endToId (B := B)) X Y

example {X X' Y Y' : DD.End2} (η : X ⟶ X') (θ : Y ⟶ Y') :
    (endToId.map η ⊗ₘ endToId.map θ) ≫ (tensorComparison X' Y').hom =
      (tensorComparison X Y).hom ≫ endToId.map (η ⊗ₘ θ) :=
  Functor.LaxMonoidal.μ_natural (endToId (B := B)) η θ

example {X Y : DD.End2} (η : X ⟶ Y) : HEq (endToId.map η) η :=
  endToId_map_heq η

end CategoryTheory.Tricategory.DoublyDegenerateClient
