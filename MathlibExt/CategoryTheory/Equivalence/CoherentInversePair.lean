/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# An inverse pair with its prescribed unit and counit

The coordinate coherence fixes the first triangle for the given omega.
The resulting equivalence retains that unit literally. Its counit is the
inverse of the composite omega followed by kappa. The second triangle follows
from the actual equivalence law.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe u v

namespace CategoryTheory.CoherentInversePair

variable {C : Type u} [Category.{v} C]
  (R S : C ⥤ C) (omega : 𝟭 C ≅ R ⋙ S) (kappa : R ⋙ S ≅ S ⋙ R)

/-- The exact original coordinate-image equation. -/
def Coherence : Prop :=
  ∀ X : C, omega.hom.app (R.obj X) ≫ kappa.hom.app (R.obj X) =
    R.map (omega.hom.app X)

/-- The unit is the originally supplied transformation, without adjointification. -/
def unit : 𝟭 C ⟶ R ⋙ S := omega.hom

/-- The complete counit retains both original inverse components. -/
def counit : S ⋙ R ⟶ 𝟭 C := kappa.inv ≫ omega.inv

/-- Coordinate coherence gives the first triangle with the original maps. -/
theorem left_triangle_components (h : Coherence R S omega kappa) (X : C) :
    R.map ((unit R S omega).app X) ≫ (counit R S omega kappa).app (R.obj X) =
      𝟙 (R.obj X) := by
  change R.map (omega.hom.app X) ≫
    kappa.inv.app (R.obj X) ≫ omega.inv.app (R.obj X) = 𝟙 (R.obj X)
  rw [← h X, Category.assoc, kappa.hom_inv_id_app_assoc, omega.hom_inv_id_app]
  rfl

/-- The actual equivalence keeps the given unit and the prescribed inverse counit. -/
def equivalence (h : Coherence R S omega kappa) : C ≌ C where
  functor := R
  inverse := S
  unitIso := omega
  counitIso := (omega ≪≫ kappa).symm
  functor_unitIso_comp X := left_triangle_components R S omega kappa h X

/-- The second triangle holds for the same original unit and complete counit. -/
theorem right_triangle_components (h : Coherence R S omega kappa) (X : C) :
    (unit R S omega).app (S.obj X) ≫ S.map ((counit R S omega kappa).app X) =
      𝟙 (S.obj X) :=
  (equivalence R S omega kappa h).unit_inverse_comp X

/-- The constructed adjunction uses those two original natural transformations. -/
def adjunction (h : Coherence R S omega kappa) : R ⊣ S :=
  (equivalence R S omega kappa h).toAdjunction

@[simp]
theorem equivalence_unitIso (h : Coherence R S omega kappa) :
    (equivalence R S omega kappa h).unitIso = omega := rfl

@[simp]
theorem equivalence_counitIso (h : Coherence R S omega kappa) :
    (equivalence R S omega kappa h).counitIso = (omega ≪≫ kappa).symm := rfl

@[simp]
theorem adjunction_unit (h : Coherence R S omega kappa) :
    (adjunction R S omega kappa h).unit = unit R S omega := rfl

@[simp]
theorem adjunction_counit (h : Coherence R S omega kappa) :
    (adjunction R S omega kappa h).counit = counit R S omega kappa := rfl

end CategoryTheory.CoherentInversePair
