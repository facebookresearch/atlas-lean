/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Subobject.FamilyMap
public import Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks

/-!
# The actual limiting cone of a monic family

An intersection of image subobjects is the wide pullback of the original
monic arrows. This uses their native underlying-object charts and image
factorization; it does not require distinct subobjects or a faithful functor.
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits
universe u v w

namespace CategoryTheory.Subobject

variable {C : Type u} [Category.{v} C] [HasImages C] [HasPullbacks C]
  [∀ A : C, CompleteSemilatticeInf (Subobject A)]
variable {ι : Type w} {X : C} (E : ι → C) (a : ∀ i, E i ⟶ X) [∀ i, Mono (a i)]

private lemma cone_iInf_le (i : ι) : (⨅ k, mk (a k)) ≤ mk (a i) :=
  Subobject.sInf_le (Set.range (fun i => mk (a i))) (mk (a i)) ⟨i, rfl⟩

private lemma cone_le_iInf (V : Subobject X) (h : ∀ i, V ≤ mk (a i)) :
    V ≤ ⨅ i, mk (a i) :=
  Subobject.le_sInf (Set.range (fun i => mk (a i))) V (by rintro W ⟨i, rfl⟩; exact h i)

abbrev arrowIntersection : Subobject X := ⨅ i, mk (a i)

def arrowIntersectionProjection (i : ι) : (arrowIntersection E a : C) ⟶ E i :=
  ofLE _ _ (cone_iInf_le E a i) ≫ (underlyingIso (a i)).hom

@[reassoc]
lemma arrowIntersectionProjection_arrow (i : ι) :
    arrowIntersectionProjection E a i ≫ a i = (arrowIntersection E a).arrow := by
  rw [arrowIntersectionProjection, Category.assoc, underlyingIso_hom_comp_eq_mk, ofLE_arrow]

def arrowIntersectionCone : WidePullbackCone a :=
  WidePullbackCone.mk (arrowIntersection E a).arrow (arrowIntersectionProjection E a)
    (arrowIntersectionProjection_arrow E a)

private lemma coneImage_le_intersection (s : WidePullbackCone a) :
    imageSubobject s.base ≤ arrowIntersection E a := by
  apply cone_le_iInf E a
  intro i
  let h : MonoFactorisation s.base :=
    { I := E i, m := a i, e := s.π i, fac := s.condition i }
  exact mk_le_mk_of_comm (image.lift s.base h) (image.lift_fac s.base h)

def arrowIntersectionLift (s : WidePullbackCone a) : s.pt ⟶ (arrowIntersection E a : C) :=
  factorThruImageSubobject s.base ≫ ofLE _ _ (coneImage_le_intersection E a s)

@[reassoc]
lemma arrowIntersectionLift_base (s : WidePullbackCone a) :
    arrowIntersectionLift E a s ≫ (arrowIntersection E a).arrow = s.base := by
  rw [arrowIntersectionLift, Category.assoc, ofLE_arrow, imageSubobject_arrow_comp]

@[reassoc]
lemma arrowIntersectionLift_π (s : WidePullbackCone a) (i : ι) :
    arrowIntersectionLift E a s ≫ arrowIntersectionProjection E a i = s.π i := by
  apply (cancel_mono (a i)).1
  rw [Category.assoc, arrowIntersectionProjection_arrow, arrowIntersectionLift_base,
    s.condition i]

/-- Native limiting-cone data, with actual factor and uniqueness equations. -/
def arrowIntersectionConeIsLimit : IsLimit (arrowIntersectionCone E a) :=
  WidePullbackCone.IsLimit.mk _ (arrowIntersectionLift E a)
    (arrowIntersectionLift_base E a) (arrowIntersectionLift_π E a) (by
      intro s f hbase _
      apply (cancel_mono (arrowIntersection E a).arrow).1
      exact hbase.trans (arrowIntersectionLift_base E a s).symm)

/-- Subobject families use the same cone, over their actual chosen underlying objects. -/
def familyIntersectionCone (U : ι → Subobject X) : WidePullbackCone (fun i => (U i).arrow) :=
  arrowIntersectionCone (fun i => (U i : C)) (fun i => (U i).arrow)

def familyIntersectionConeIsLimit (U : ι → Subobject X) : IsLimit (familyIntersectionCone U) :=
  arrowIntersectionConeIsLimit _ _

end CategoryTheory.Subobject
