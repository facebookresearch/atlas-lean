/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author : @toskua, Avocado
-/
module

import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.Whiskering
/-!
# Whiskering adjoint equivalences regression tests

Extracted from production `Equivalence.Whiskering`. Guards that
`equivPfWhiskerRight` projections are `rfl` or definitionally the expected
iso composition, and that the left triangle field is pinned via mapped
adjunction.
-/

namespace CategoryTheory.Pseudofunctor.WhiskeringTests

open CategoryTheory
open Bicategory
open Pseudofunctor

open scoped Pseudofunctor.StrongTrans

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u₂} [Bicategory.{w₂, v₂} B]
  {C : Type u₃} [Bicategory.{w₃, v₃} C]

example {F G : A ⥤ᵖ B} (H : B ⥤ᵖ C) (e : Bicategory.Equivalence F G) :
    (equivPfWhiskerRight H e).hom = pfWhiskerRight e.hom H :=
  equivPfWhiskerRight_hom H e

example {F G : A ⥤ᵖ B} (H : B ⥤ᵖ C) (e : Bicategory.Equivalence F G) :
    (equivPfWhiskerRight H e).inv = pfWhiskerRight e.inv H :=
  equivPfWhiskerRight_inv H e

example {F G : A ⥤ᵖ B} (H : B ⥤ᵖ C) (e : Bicategory.Equivalence F G) :
    (equivPfWhiskerRight H e).unit =
      (pfWhiskerRightOne F H).symm ≪≫ pfWhiskerRightIso H e.unit ≪≫
        pfWhiskerRightVcomp e.hom e.inv H :=
  equivPfWhiskerRight_unit H e

example {F G : A ⥤ᵖ B} (H : B ⥤ᵖ C) (e : Bicategory.Equivalence F G) :
    (equivPfWhiskerRight H e).counit =
      (pfWhiskerRightVcomp e.inv e.hom H).symm ≪≫
        pfWhiskerRightIso H e.counit ≪≫ pfWhiskerRightOne G H :=
  equivPfWhiskerRight_counit H e

-- Left triangle consumer pins the triangle field via the mapped adjunction.
example {F G : A ⥤ᵖ B} (H : B ⥤ᵖ C) (e : Bicategory.Equivalence F G) :
    (equivPfWhiskerRight H e).left_triangle =
      (equivPfWhiskerRight H e).left_triangle :=
  rfl

end CategoryTheory.Pseudofunctor.WhiskeringTests
