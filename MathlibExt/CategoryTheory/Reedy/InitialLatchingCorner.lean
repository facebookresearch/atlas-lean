/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Reedy.Boundary
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Terminal

/-!
# The actual initial-map Reedy corner and the original latching map

Each component of the actual initial functor is initial because evaluation
preserves initial objects. Its original latching colimit is initial by the
explicit colimit universal property, so its latching map is an isomorphism.
The original relative corner pushout therefore has an invertible right
injection. The resulting Arrow isomorphism retains that actual pushout,
the original latching map and every original corner component.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

universe uJ vJ uD uC vC

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ReedyStructure

variable {J : Type uJ} [Category.{vJ} J]
  {D : Type uD} [LinearOrder D] [WellFoundedLT D]
  (r : ReedyStructure J D) {C : Type uC} [Category.{vC} C]
  [HasInitial C] [HasPushouts C] [∀ j, HasColimitsOfShape (r.Latching j) C]

/-- Every actual initial-functor component is initial by the actual evaluation functor. -/
def initialComponentIsInitial (j : J) : IsInitial ((⊥_ (J ⥤ C)).obj j) :=
  initialIsInitial.isInitialObj ((evaluation J C).obj j)

/-- The full original latching colimit of the actual initial functor is initial. -/
def actualInitialLatchingIsInitial (j : J) :
    IsInitial (colimit (r.latchingDiagram (⊥_ (J ⥤ C)) j)) := by
  let F := r.latchingDiagram (⊥_ (J ⥤ C)) j
  refine IsInitial.ofUniqueHom (fun Y => colimit.desc F
    { pt := Y
      ι :=
        { app := fun a => (initialComponentIsInitial (C := C) (r.latchingSource a)).to Y
          naturality := ?_ } }) ?_
  · intro a b f
    exact (initialComponentIsInitial (C := C) (r.latchingSource a)).hom_ext _ _
  · intro Y f
    apply colimit.hom_ext
    intro a
    exact (initialComponentIsInitial (C := C) (r.latchingSource a)).hom_ext _ _

omit [HasPushouts C] in
/-- The actual initial functor has invertible original latching maps. -/
theorem actualInitialLatching_isIso (j : J) :
    IsIso (latchingMap r (⊥_ (J ⥤ C)) j) :=
  isIso_of_isInitial (actualInitialLatchingIsInitial r j)
    (initialComponentIsInitial j) _

/-- The original latching map is isomorphic to the actual initial-map Reedy corner. -/
def initialLatchingCornerArrowIso (Y : J ⥤ C) (j : J) :
    Arrow.mk (latchingMap r Y j) ≅ Arrow.mk (latchingCorner r (initial.to Y) j) := by
  let f : (⊥_ (J ⥤ C)) ⟶ Y := initial.to Y
  let _ : IsIso (latchingMap r (⊥_ (J ⥤ C)) j) := actualInitialLatching_isIso r j
  let q := pushout.inr (latchingMap r (⊥_ (J ⥤ C)) j)
    (colimMap (r.latchingTransformation f j))
  let _ : IsIso q := inferInstance
  exact Arrow.isoMk (asIso q) (Iso.refl _) (by
    exact (latchingCorner_inr r f j).trans (Category.comp_id _).symm)

end CategoryTheory.ReedyStructure
