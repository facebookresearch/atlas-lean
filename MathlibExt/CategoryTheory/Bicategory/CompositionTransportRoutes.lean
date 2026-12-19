/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.CategoryTheory.Bicategory.CompositionTransportComparison
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Ext

/-!
# Finite routes through genuine binary inverse choices

The actual comparison pseudofunctor depends only on its two endpoint
choices. Intermediate specified inverse choices cancel on the unit and
compositor Isos, including all finite routes and their associated icons.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe u v w
open CategoryTheory CategoryTheory.Bicategory
namespace CategoryTheory.Bicategory.CompositionTransport
variable {B : Type u} [Bicategory.{w,v} B]

/-- Two actual choice comparisons compose to the direct comparison, on all original data. -/
theorem compare_comp (d e t : Data (B := B)) :
    (compare d e).comp (compare e t) = compare d t := by
  apply Pseudofunctor.ext' (by rfl)
  · intro a
    apply heq_of_eq
    apply Iso.ext
    change ((𝟙 (𝟙 a.value)) ≫ (𝟙 (𝟙 a.value))) ≫
      ((𝟙 (𝟙 a.value)) ≫ (𝟙 (𝟙 a.value))) =
      (𝟙 (𝟙 a.value)) ≫ (𝟙 (𝟙 a.value))
    simp only [Category.id_comp]
  · intro a b c f g
    apply heq_of_eq
    apply Iso.ext
    change ((d.comparison a.value b.value c.value).inv.app (f,g) ≫
        (e.comparison a.value b.value c.value).hom.app (f,g)) ≫
      ((e.comparison a.value b.value c.value).inv.app (f,g) ≫
        (t.comparison a.value b.value c.value).hom.app (f,g)) =
      (d.comparison a.value b.value c.value).inv.app (f,g) ≫
        (t.comparison a.value b.value c.value).hom.app (f,g)
    simp only [Category.assoc, Iso.hom_inv_id_app_assoc]

/-- The actual self comparison is the identity pseudofunctor, without changing original Hom data. -/
theorem compare_refl (d : Data (B := B)) : compare d d = Pseudofunctor.id (Obj d) := by
  apply Pseudofunctor.ext' (by rfl)
  · intro a
    apply heq_of_eq
    exact compare_mapId d d a
  · intro a b c f g
    apply heq_of_eq
    rw [compare_mapComp]
    apply Iso.ext
    exact Iso.inv_hom_id_app _ _

/-- Changing a genuine binary inverse choice and changing back is exactly the identity comparison. -/
theorem compare_inverse (d e : Data (B := B)) :
    (compare d e).comp (compare e d) = Pseudofunctor.id (Obj d) := by
  rw [compare_comp,compare_refl]

/-- Three actual inverse-choice changes obey the same original associative pasting. -/
theorem compare_associativity (d e t s : Data (B := B)) :
    ((compare d e).comp (compare e t)).comp (compare t s) =
      (compare d e).comp ((compare e t).comp (compare t s)) :=
  Pseudofunctor.comp_assoc _ _ _

/-- A finite route records only the actual intermediate composition choices. -/
inductive Route : Data (B := B) → Data (B := B) → Type (max u v w)
  | nil (d : Data (B := B)) : Route d d
  | cons (d e t : Data (B := B)) (rest : Route e t) : Route d t

namespace Route

/-- Compose the actual comparison pseudofunctors along a finite route. -/
def toFunctor {d e : Data (B := B)} : Route d e → Pseudofunctor (Obj d) (Obj e)
  | .nil d => Pseudofunctor.id (Obj d)
  | .cons d e t r => (compare d e).comp r.toFunctor

/-- Every finite actual route is the canonical endpoint comparison on all original data. -/
theorem toFunctor_eq_compare {d e : Data (B := B)} (r : Route d e) :
    r.toFunctor = compare d e := by
  induction r with
  | nil d => exact (compare_refl d).symm
  | cons d e t r ih =>
      change (compare d e).comp r.toFunctor = compare d t
      rw [ih,compare_comp]

/-- Two actual finite routes with the same inverse choices at their endpoints agree. -/
theorem independent {d e : Data (B := B)} (r s : Route d e) :
    r.toFunctor = s.toFunctor := r.toFunctor_eq_compare.trans s.toFunctor_eq_compare.symm

/-- Concatenate two finite routes of genuine binary inverse choices. -/
def append {d e t : Data (B := B)} : Route d e → Route e t → Route d t
  | .nil _, s => s
  | .cons d f e r, s => .cons d f t (r.append s)

/-- Concatenation pastes the actual endpoint comparison pseudofunctors. -/
theorem append_functor {d e t : Data (B := B)} (r : Route d e) (s : Route e t) :
    (r.append s).toFunctor = r.toFunctor.comp s.toFunctor := by
  rw [toFunctor_eq_compare,toFunctor_eq_compare,toFunctor_eq_compare,compare_comp]

/-- A finite route retains every actual original two-cell. -/
theorem map₂ {d e : Data (B := B)} (r : Route d e) {a b : Obj d} {f g : a ⟶ b}
    (η : f ⟶ g) : HEq (r.toFunctor.map₂ η) η := by
  rw [toFunctor_eq_compare]
  exact heq_of_eq (compare_map₂ d e η)

/-- A finite route uses the same specified original object function. -/
def fixed {d e : Data (B := B)} (r : Route d e) :
    Pseudofunctor.WithObjects (retag d e) where
  functor := r.toFunctor
  obj_eq := by rw [r.toFunctor_eq_compare]; rfl

private theorem fixedExt {d e : Data (B := B)}
    (F G : Pseudofunctor.WithObjects (retag d e)) (h : F.functor = G.functor) : F = G := by
  cases F
  cases G
  cases h
  rfl

/-- The finite route's fixed-object data equal the direct original comparison data. -/
theorem fixed_eq {d e : Data (B := B)} (r : Route d e) :
    r.fixed = fixedCompare d e := fixedExt _ _ r.toFunctor_eq_compare

/-- The actual finite-route comparison icon is induced by the proved equality of original data. -/
def icon {d e : Data (B := B)} (r : Route d e) :
    Pseudofunctor.Icon r.fixed (fixedCompare d e) := by
  rw [r.fixed_eq]
  exact Pseudofunctor.Icon.refl _

end Route
end CategoryTheory.Bicategory.CompositionTransport
