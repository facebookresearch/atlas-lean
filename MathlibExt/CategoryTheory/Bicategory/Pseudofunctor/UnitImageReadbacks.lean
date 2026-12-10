/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor

/-!
# Both directions of the actual native unitor image maps

Each whole unitor is mapped through the SAME pseudofunctor compositor
and identity constraint. Equality of the actual image Isos retains
both complete native inverse triangles and exposes both directions.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe uB vB wB uC vC wC

open CategoryTheory Bicategory
open scoped Bicategory

namespace CategoryTheory.Pseudofunctor

variable {B : Type uB} [Bicategory.{wB, vB} B]
  {C : Type uC} [Bicategory.{wC, vC} C] (Q : B ⥤ᵖ C)
  {a b : B} (f : a ⟶ b)

/-- The entire original left unitor image retains the SAME identity and compositor maps. -/
def leftUnitorImage : Q.map (𝟙 a ≫ f) ≅ Q.map f :=
  Q.mapComp (𝟙 a) f ≪≫ whiskerRightIso (Q.mapId a) (Q.map f) ≪≫ λ_ (Q.map f)

/-- The original right unitor image retains the opposite SAME complete native paste. -/
def rightUnitorImage : Q.map (f ≫ 𝟙 b) ≅ Q.map f :=
  Q.mapComp f (𝟙 b) ≪≫ whiskerLeftIso (Q.map f) (Q.mapId b) ≪≫ ρ_ (Q.map f)

/-- Mapping the actual original left unitor Iso gives precisely its whole image paste. -/
theorem map2LeftUnitorIso : Q.map₂Iso (λ_ f) = leftUnitorImage Q f := by
  apply Iso.ext
  exact Q.map₂_left_unitor f

/-- The actual right unitor Iso has the SAME whole compositor/identity image. -/
theorem map2RightUnitorIso : Q.map₂Iso (ρ_ f) = rightUnitorImage Q f := by
  apply Iso.ext
  exact Q.map₂_right_unitor f

/-- The reverse left unitor map is the inverse of that SAME full image word. -/
theorem map2LeftUnitorInv : Q.map₂ (λ_ f).inv = (leftUnitorImage Q f).inv :=
  congrArg Iso.inv (map2LeftUnitorIso Q f)

/-- The reverse right unitor map retains the inverse of the SAME native image paste. -/
theorem map2RightUnitorInv : Q.map₂ (ρ_ f).inv = (rightUnitorImage Q f).inv :=
  congrArg Iso.inv (map2RightUnitorIso Q f)

end CategoryTheory.Pseudofunctor
