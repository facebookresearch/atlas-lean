/-
Copyright (c) 2026 Tsutomu Okano. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tsutomu Okano
-/
module
public import Mathlib.CategoryTheory.Monad.Basic

/-!
# Idempotent monads from coherent natural units

Adapted from `SyntheticGeometry/CategoryTheory/Cohesive/CoherentUnitMonad.lean`.

For `η : 𝟭 C ⟶ F`, suppose `F.map (η.app X) = η.app (F.obj X)` and each
`η.app (F.obj X)` is invertible. The multiplication
`μ.app X = inv (η.app (F.obj X))` satisfies the monad unit and associativity
laws. Its components are invertible, so the monad is idempotent.
-/

@[expose] public section

noncomputable section

open CategoryTheory Functor

namespace CategoryTheory.Monad

universe v u

variable {C : Type u} [Category.{v} C]

/-- The natural isomorphism `F ≅ F ⋙ F` with component `η.app (F.obj X)`
and inverse component `inv (η.app (F.obj X))`. -/
def pointedImageUnitIso (F : C ⥤ C) (η : 𝟭 C ⟶ F)
    (imageIso : ∀ X, IsIso (η.app (F.obj X))) : F ≅ F ⋙ F :=
  NatIso.ofComponents (fun X => @asIso C _ _ _ (η.app (F.obj X)) (imageIso X)) (by
    intro X Y f
    exact η.naturality (F.map f))

/-- A monad with underlying functor `F`, unit `η`, and multiplication
`μ.app X = inv (η.app (F.obj X))`, when `F.map (η.app X) = η.app (F.obj X)`
and every image unit is invertible. -/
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

/-- The monad `ofCoherentUnit F η mapUnit imageIso` has underlying functor `F`. -/
@[simp]
theorem ofCoherentUnit_toFunctor (F : C ⥤ C) (η : 𝟭 C ⟶ F)
    (mapUnit : ∀ X, F.map (η.app X) = η.app (F.obj X))
    (imageIso : ∀ X, IsIso (η.app (F.obj X))) :
    (ofCoherentUnit F η mapUnit imageIso).toFunctor = F :=
  rfl

/-- The unit of `ofCoherentUnit F η mapUnit imageIso` is `η`. -/
@[simp]
theorem ofCoherentUnit_unit (F : C ⥤ C) (η : 𝟭 C ⟶ F)
    (mapUnit : ∀ X, F.map (η.app X) = η.app (F.obj X))
    (imageIso : ∀ X, IsIso (η.app (F.obj X))) :
    (ofCoherentUnit F η mapUnit imageIso).η = η :=
  rfl

/-- The multiplication of `ofCoherentUnit F η mapUnit imageIso` at `X` is
`inv (η.app (F.obj X))`. -/
@[simp]
theorem ofCoherentUnit_mul_app (F : C ⥤ C) (η : 𝟭 C ⟶ F)
    (mapUnit : ∀ X, F.map (η.app X) = η.app (F.obj X))
    (imageIso : ∀ X, IsIso (η.app (F.obj X))) (X : C) :
    (ofCoherentUnit F η mapUnit imageIso).μ.app X =
      @inv C _ _ _ (η.app (F.obj X)) (imageIso X) :=
  rfl

/-- The multiplication of `ofCoherentUnit F η mapUnit imageIso` is an isomorphism,
since each component is the inverse of an image unit. -/
instance ofCoherentUnit_multiplicationIsIso (F : C ⥤ C) (η : 𝟭 C ⟶ F)
    (mapUnit : ∀ X, F.map (η.app X) = η.app (F.obj X))
    (imageIso : ∀ X, IsIso (η.app (F.obj X))) :
    IsIso (ofCoherentUnit F η mapUnit imageIso).μ :=
  (pointedImageUnitIso F η imageIso).isIso_inv

end CategoryTheory.Monad
