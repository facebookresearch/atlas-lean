/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Pair
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.ModIsoApp

/-!
# Whole pairing of given strong transformations and modification Isos

Both transformations have the same actual source. Their components and
all naturality squares are paired directly, retaining each given unit and
compositor. The two complete modification Isos give the same paired
invertible modification, with its original forward and inverse components.
Source and both target bicategory universes remain independent.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe uA vA wA uB vB wB uC vC wC

open CategoryTheory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor.StrongTrans

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {B : Type uB} [Bicategory.{wB, vB} B]
  {C : Type uC} [Bicategory.{wC, vC} C]
  {F F' : A ⥤ᵖ B} {G G' : A ⥤ᵖ C}

/-- The same two whole transformations have their actual paired components and naturalities. -/
def pair (η : F ⟶ F') (θ : G ⟶ G') : Pseudofunctor.pair F G ⟶ Pseudofunctor.pair F' G' where
  app a := (η.app a, θ.app a)
  naturality f := (η.naturality f).prod (θ.naturality f)
  naturality_naturality := by
    intro a b f g τ
    apply Prod.ext
    · exact η.naturality_naturality τ
    · exact θ.naturality_naturality τ
  naturality_id := by
    intro a
    apply Prod.ext
    · exact η.naturality_id a
    · exact θ.naturality_id a
  naturality_comp := by
    intro a b c f g
    apply Prod.ext
    · exact η.naturality_comp f g
    · exact θ.naturality_comp f g

/-- Pairing retains the actual given object components. -/
theorem pair_app (η : F ⟶ F') (θ : G ⟶ G') (a : A) :
    (pair η θ).app a = (η.app a, θ.app a) := rfl

variable {η η' : F ⟶ F'} {θ θ' : G ⟶ G'}

/-- The two same whole given modification Isos retain their genuine common-source pairing. -/
def pairIso (i : η ≅ η') (j : θ ≅ θ') : pair η θ ≅ pair η' θ' :=
  isoMk (fun a => (Pseudofunctor.modIsoApp i a).prod (Pseudofunctor.modIsoApp j a)) (by
    intro a b f
    apply Prod.ext
    · exact i.hom.as.naturality f
    · exact j.hom.as.naturality f)

/-- The paired whole modification has precisely both original forward components. -/
theorem pairIso_hom_app (i : η ≅ η') (j : θ ≅ θ') (a : A) :
    (pairIso i j).hom.as.app a = (i.hom.as.app a, j.hom.as.app a) := rfl

/-- The paired selected inverse retains precisely both original inverse components. -/
theorem pairIso_inv_app (i : η ≅ η') (j : θ ≅ θ') (a : A) :
    (pairIso i j).inv.as.app a = (i.inv.as.app a, j.inv.as.app a) := rfl

end CategoryTheory.Pseudofunctor.StrongTrans
