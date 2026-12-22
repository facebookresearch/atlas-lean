/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module
public import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Mathlib.CategoryTheory.Equivalence

/-!
# A specified original object section and actual local inverse functors

The input keeps a specified source object over each target object and
an actual equivalence of each corresponding Hom category. Its forward
functor is the original pseudofunctor Hom action after the proved object
section equalities. No compositor or pseudofunctor coherence outcome is
an input; those are derived from the actual forward maps.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe uB vB wB uC vC wC

open CategoryTheory
open scoped Bicategory

namespace CategoryTheory.Pseudofunctor

variable {B : Type uB} [Bicategory.{wB, vB} B]
  {C : Type uC} [Bicategory.{wC, vC} C]

/-- Retype actual Hom objects only along their two supplied object equalities. -/
def homReindex {a b a' b' : C} (ha : a = a') (hb : b = b') :
    (a ⟶ b) ⥤ (a' ⟶ b') := by
  cases ha
  cases hb
  exact 𝟭 _

/-- An actual specified object section and native local categorical inverses, with exact forward readback. -/
structure SpecifiedLocalInverse (F : B ⥤ᵖ C) where
  /-- The prescribed original preimage object. -/
  obj : C → B
  /-- Its image is the SAME target object, before quotienting. -/
  obj_section (a : C) : F.obj (obj a) = a
  /-- The actual local Hom equivalence, retaining its selected inverse functor. -/
  homEquivalence (a b : C) : (obj a ⟶ obj b) ≌ (a ⟶ b)
  /-- The forward is the SAME original Hom functor after only the object retypings. -/
  hom_forward (a b : C) : (homEquivalence a b).functor =
    F.toPrelaxFunctor.mapFunctor (obj a) (obj b) ⋙ homReindex (obj_section a) (obj_section b)

end CategoryTheory.Pseudofunctor
