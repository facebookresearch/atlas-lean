/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.SpecifiedLocalInverseConstraints

@[expose] public section

/-!
# Exact image readbacks of the specified inverse comparison Isos

The unit and compositor are the SAME fully faithful lifts of their
actual original image words. Both directions read back literally in
the native local Hom functor, providing the reflection step for
derived inverse pseudofunctor coherence.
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

/-- The actual lifted inverse unitor retains the SAME whole image comparison. -/
theorem mapId_hom_image (a : C) :
    (D.forwardEquivalence a a).functor.map (D.mapId a).hom = (D.mapIdImage a).hom :=
  (D.forwardEquivalence a a).fullyFaithfulFunctor.map_preimage _

/-- The opposite inverse-unitor direction retains its SAME whole image word. -/
theorem mapId_inv_image (a : C) :
    (D.forwardEquivalence a a).functor.map (D.mapId a).inv = (D.mapIdImage a).inv :=
  (D.forwardEquivalence a a).fullyFaithfulFunctor.map_preimage _

/-- The actual lifted inverse compositor has the SAME whole original image word. -/
theorem mapComp_hom_image {a b c : C} (f : a ⟶ b) (g : b ⟶ c) :
    (D.forwardEquivalence a c).functor.map (D.mapComp f g).hom = (D.mapCompImage f g).hom :=
  (D.forwardEquivalence a c).fullyFaithfulFunctor.map_preimage _

/-- The opposite compositor direction retains the SAME inverse image word and triangles. -/
theorem mapComp_inv_image {a b c : C} (f : a ⟶ b) (g : b ⟶ c) :
    (D.forwardEquivalence a c).functor.map (D.mapComp f g).inv = (D.mapCompImage f g).inv :=
  (D.forwardEquivalence a c).fullyFaithfulFunctor.map_preimage _

/-- The actual reindexed original forward Hom map has the SAME compositor image. -/
theorem mapComp_hom_forward {a b c : C} (f : a ⟶ b) (g : b ⟶ c) :
    (D.forward a c).map (D.mapComp f g).hom = (D.mapCompImage f g).hom := by
  exact D.mapComp_hom_image f g

end CategoryTheory.Pseudofunctor.SpecifiedLocalInverse
