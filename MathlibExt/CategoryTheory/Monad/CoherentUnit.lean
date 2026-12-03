/-
Copyright (c) 2026 Tsutomu Okano. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tsutomu Okano
-/
module
public import Mathlib.CategoryTheory.Monad.Basic

/-!
# An actual monad from a coherently idempotent pointed functor

An actual pointed endofunctor has an actual idempotent monad structure when
its two units after reflection agree and that common image unit is
invertible. The multiplication is the actual inverse image unit. The given
coherence proves the right-unit and associativity laws; it is not inferred
from intended modal semantics.

No product, left-exact, topos or cohesive hypothesis is needed for this
ordinary categorical construction.
-/

@[expose] public section

noncomputable section

open CategoryTheory Functor

namespace CategoryTheory.Monad

universe v u

variable {C : Type u} [Category.{v} C]

/-- The actual unit after the pointed functor is naturally invertible when
its given image-unit components are invertible. -/
def pointedImageUnitIso (F : C ⥤ C) (η : 𝟭 C ⟶ F)
    (imageIso : ∀ X, IsIso (η.app (F.obj X))) : F ≅ F ⋙ F :=
  NatIso.ofComponents (fun X => @asIso C _ _ _ (η.app (F.obj X)) (imageIso X)) (by
    intro X Y f
    exact η.naturality (F.map f))

/-- The actual coherent pointed data construct a monad whose multiplication
is the inverse original image unit. -/
def ofCoherentUnit (F : C ⥤ C) (η : 𝟭 C ⟶ F)
    (mapUnit : ∀ X, F.map (η.app X) = η.app (F.obj X))
    (imageIso : ∀ X, IsIso (η.app (F.obj X))) : Monad C where
  toFunctor := F
  η := η
  μ := (pointedImageUnitIso F η imageIso).inv
  assoc X := by
    let : IsIso (η.app (F.obj X)) := imageIso X
    let : IsIso (η.app (F.obj (F.obj X))) := imageIso (F.obj X)
    have hm : F.map ((pointedImageUnitIso F η imageIso).inv.app X) =
        (pointedImageUnitIso F η imageIso).inv.app (F.obj X) := by
      change F.map (inv (η.app (F.obj X))) = inv (η.app (F.obj (F.obj X)))
      rw [Functor.map_inv]
      apply IsIso.inv_eq_of_hom_inv_id
      rw [mapUnit (F.obj X)]
      exact IsIso.hom_inv_id _
    exact congrArg (fun f => f ≫ (pointedImageUnitIso F η imageIso).inv.app X) hm
  left_unit X := (pointedImageUnitIso F η imageIso).hom_inv_id_app X
  right_unit X := by
    change F.map (η.app X) ≫ (pointedImageUnitIso F η imageIso).inv.app X = 𝟙 (F.obj X)
    rw [mapUnit X]
    exact (pointedImageUnitIso F η imageIso).hom_inv_id_app X

/-- The actual constructed monad retains the exact original functor. -/
@[simp]
theorem ofCoherentUnit_toFunctor (F : C ⥤ C) (η : 𝟭 C ⟶ F)
    (mapUnit : ∀ X, F.map (η.app X) = η.app (F.obj X))
    (imageIso : ∀ X, IsIso (η.app (F.obj X))) :
    (ofCoherentUnit F η mapUnit imageIso).toFunctor = F :=
  rfl

/-- The actual constructed monad retains the exact original unit. -/
@[simp]
theorem ofCoherentUnit_unit (F : C ⥤ C) (η : 𝟭 C ⟶ F)
    (mapUnit : ∀ X, F.map (η.app X) = η.app (F.obj X))
    (imageIso : ∀ X, IsIso (η.app (F.obj X))) :
    (ofCoherentUnit F η mapUnit imageIso).η = η :=
  rfl

/-- The multiplication is exactly the inverse of the given unit on the image. -/
@[simp]
theorem ofCoherentUnit_mul_app (F : C ⥤ C) (η : 𝟭 C ⟶ F)
    (mapUnit : ∀ X, F.map (η.app X) = η.app (F.obj X))
    (imageIso : ∀ X, IsIso (η.app (F.obj X))) (X : C) :
    (ofCoherentUnit F η mapUnit imageIso).μ.app X =
      @inv C _ _ _ (η.app (F.obj X)) (imageIso X) :=
  rfl

/-- The actual multiplication is naturally invertible, so the monad is
idempotent. -/
instance ofCoherentUnit_multiplicationIsIso (F : C ⥤ C) (η : 𝟭 C ⟶ F)
    (mapUnit : ∀ X, F.map (η.app X) = η.app (F.obj X))
    (imageIso : ∀ X, IsIso (η.app (F.obj X))) :
    IsIso (ofCoherentUnit F η mapUnit imageIso).μ :=
  (pointedImageUnitIso F η imageIso).isIso_inv

end CategoryTheory.Monad
