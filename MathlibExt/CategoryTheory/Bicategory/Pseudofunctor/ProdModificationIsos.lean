/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Prod
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.ModIsoApp
import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo

/-!
# Products of the same whole comparison modification Isos

Two given complete modification Isos retain their actual forward and
inverse components in the product strong transformations. Their original
one-cell naturality equations prove the product modification naturality.
All four source/target bicategory universes remain independent.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe uA vA wA uB vB wB uC vC wC uD vD wD

open CategoryTheory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor.StrongTrans

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {B : Type uB} [Bicategory.{wB, vB} B]
  {C : Type uC} [Bicategory.{wC, vC} C]
  {D : Type uD} [Bicategory.{wD, vD} D]
  {F F' : A ⥤ᵖ B} {G G' : C ⥤ᵖ D}
  {η η' : F ⟶ F'} {θ θ' : G ⟶ G'}

/-- The same two whole modification Isos give the genuine product comparison modification. -/
def prodIso (i : η ≅ η') (j : θ ≅ θ') : prod η θ ≅ prod η' θ' :=
  isoMk (fun a => (Pseudofunctor.modIsoApp i a.1).prod (Pseudofunctor.modIsoApp j a.2)) (by
    intro a b f
    apply Prod.ext
    · exact i.hom.as.naturality f.1
    · exact j.hom.as.naturality f.2)

/-- The product modification retains exactly both original forward components. -/
theorem prodIso_hom_app (i : η ≅ η') (j : θ ≅ θ') (a : A × C) :
    (prodIso i j).hom.as.app a = (i.hom.as.app a.1, j.hom.as.app a.2) := rfl

/-- The product inverse modification retains exactly both original selected inverse components. -/
theorem prodIso_inv_app (i : η ≅ η') (j : θ ≅ θ') (a : A × C) :
    (prodIso i j).inv.as.app a = (i.inv.as.app a.1, j.inv.as.app a.2) := rfl

end CategoryTheory.Pseudofunctor.StrongTrans
