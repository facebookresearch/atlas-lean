/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/
module

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.ModIsoAppComposition
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.ModIsoAppPasting

/-! Both ordinary import paths retain canonical whole-Iso evaluation APIs. -/

namespace CategoryTheory.Pseudofunctor

open Bicategory
open scoped Pseudofunctor.StrongTrans

universe uX vX wX uY vY wY

variable {X : Type uX} [Bicategory.{wX, vX} X]
  {Y : Type uY} [Bicategory.{wY, vY} Y]

example {F G : X ⥤ᵖ Y} {η θ υ : F ⟶ G}
    (N : η ≅ θ) (M : θ ≅ υ) (a : X) :
    modIsoApp (N ≪≫ M) a = modIsoApp N a ≪≫ modIsoApp M a :=
  modIsoApp_trans N M a

example {F G : X ⥤ᵖ Y} {η θ : F ⟶ G}
    (N : η ≅ θ) (a : X) : modIsoApp N.symm a = (modIsoApp N a).symm :=
  modIsoApp_symm N a

example {F G H : X ⥤ᵖ Y} (η : F ⟶ G)
    {θ υ : G ⟶ H} (N : θ ≅ υ) (a : X) :
    modIsoApp (whiskerLeftIso η N) a = whiskerLeftIso (η.app a) (modIsoApp N a) :=
  modIsoApp_whiskerLeftIso η N a

example {F G H : X ⥤ᵖ Y}
    {η θ : F ⟶ G} (N : η ≅ θ) (υ : G ⟶ H) (a : X) :
    modIsoApp (whiskerRightIso N υ) a = whiskerRightIso (modIsoApp N a) (υ.app a) :=
  modIsoApp_whiskerRightIso N υ a

example {F G H K : X ⥤ᵖ Y}
    (τ : F ⟶ G) (υ : G ⟶ H) (ω : H ⟶ K) (a : X) :
    modIsoApp (α_ τ υ ω) a = α_ (τ.app a) (υ.app a) (ω.app a) :=
  modIsoApp_associator τ υ ω a

example {F G H : X ⥤ᵖ Y} (τ : F ⟶ G)
    {υ ω : G ⟶ H} (E : υ ≅ ω) (a : X) :
    modIsoApp (Bicategory.whiskerLeftIso τ E) a =
      Bicategory.whiskerLeftIso (τ.app a) (modIsoApp E a) :=
  modIsoApp_whiskerLeftIso τ E a

example {F G H : X ⥤ᵖ Y}
    {τ υ : F ⟶ G} (E : τ ≅ υ) (ω : G ⟶ H) (a : X) :
    modIsoApp (Bicategory.whiskerRightIso E ω) a =
      Bicategory.whiskerRightIso (modIsoApp E a) (ω.app a) :=
  modIsoApp_whiskerRightIso E ω a

#print axioms CategoryTheory.Pseudofunctor.modIsoApp_trans
#print axioms CategoryTheory.Pseudofunctor.modIsoApp_symm
#print axioms CategoryTheory.Pseudofunctor.modIsoApp_whiskerLeftIso
#print axioms CategoryTheory.Pseudofunctor.modIsoApp_whiskerRightIso
#print axioms CategoryTheory.Pseudofunctor.modIsoApp_associator

end CategoryTheory.Pseudofunctor
