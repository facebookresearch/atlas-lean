/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.SpecifiedLocalInverseReflection
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.LocalInverseCounitPasting

@[expose] public section

/-!
# Native image squares of the specified inverse compositor

These image squares use the actual local counit naturality and original
forward pseudofunctor compositor. Their reflection through the SAME
fully faithful Hom comparison derives the inverse compositor laws;
no desired square is supplied in the data.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe uB vB wB uC vC wC

open CategoryTheory
open scoped Bicategory

namespace CategoryTheory.Pseudofunctor.SpecifiedLocalInverse

variable {B : Type uB} [Bicategory.{wB, vB} B]
  {C : Type uC} [Bicategory.{wC, vC} C]
  {F : B ⥤ᵖ C} (D : F.SpecifiedLocalInverse)

set_option backward.isDefEq.respectTransparency false in
/-- The SAME lifted inverse compositor's forward image and local counits give its actual composite comparison. -/
theorem mapComp_counit {a b c : C} (f : a ⟶ b) (g : b ⟶ c) :
    (F.toPrelaxFunctor.mapFunctor (D.obj a) (D.obj c) ⋙
      Pseudofunctor.homReindex (D.obj_section a) (D.obj_section c)).map (D.mapComp f g).hom ≫
      (D.forwardComp (D.prelax.map f) (D.prelax.map g)).hom ≫
      (D.mapIso f).hom ▷
        (F.toPrelaxFunctor.mapFunctor (D.obj b) (D.obj c) ⋙
          Pseudofunctor.homReindex (D.obj_section b) (D.obj_section c)).obj (D.prelax.map g) ≫
      f ◁ (D.mapIso g).hom = (D.mapIso (f ≫ g)).hom := by
  rw [D.mapComp_hom_forward]
  dsimp only [mapCompImage, Iso.trans_hom, Iso.symm_hom,
    Bicategory.whiskerLeftIso, Bicategory.whiskerRightIso]
  simpa only [Category.assoc] using Bicategory.localInverseCounitPasting (D.mapIso (f ≫ g)) (D.mapIso f) (D.mapIso g)
    (D.forwardComp (D.prelax.map f) (D.prelax.map g))

end CategoryTheory.Pseudofunctor.SpecifiedLocalInverse
