/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.Algebra.Lie.ModuleULift

/-!
# Independent coefficient heights and joint Lie maps

Equivariant coefficient maps lift between independently chosen carrier heights. Changing a
height commutes with coefficient maps, and flattening two lifts commutes with their composites.
A ground-linear map intertwining actions along a Lie homomorphism gives an equivariant lifted
map into the native pulled-back target action. All constructions use unbundled Lie modules;
the scalar, source Lie, target Lie and coefficient carrier universes are independent.
-/

@[expose] public section
noncomputable section

universe u v v' w w' w'' z z' t t'

namespace ULift

variable (R : Type u) [CommRing R] (L : Type v) [LieRing L]
  (M : Type w) [AddCommGroup M] [Module R M] [LieRingModule L M]

/-- Change the carrier height equivariantly, retaining the same underlying coefficient. -/
def lieModuleHeightEquiv : ULift.{z,w} M ≃ₗ⁅R,L⁆ ULift.{t,w} M where
  toFun m := ULift.up m.down
  invFun m := ULift.up m.down
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl
  left_inv m := by cases m; rfl
  right_inv m := by cases m; rfl

@[simp]
theorem lieModuleHeightEquiv_up (m : M) :
    lieModuleHeightEquiv R L M (ULift.up m) = ULift.up m := rfl

end ULift

namespace LieModuleHom

variable {R : Type u} [CommRing R] {L : Type v} [LieRing L]
  {M : Type w} {N : Type w'} {P : Type w''}
  [AddCommGroup M] [Module R M] [LieRingModule L M]
  [AddCommGroup N] [Module R N] [LieRingModule L N]
  [AddCommGroup P] [Module R P] [LieRingModule L P]

/-- Lift a coefficient homomorphism between independent source and target carrier heights. -/
def uliftAt (f : M →ₗ⁅R,L⁆ N) : ULift.{z,w} M →ₗ⁅R,L⁆ ULift.{z',w'} N where
  toLinearMap := (ULift.moduleEquiv : ULift.{z',w'} N ≃ₗ[R] N).symm.toLinearMap.comp
    (f.toLinearMap.comp (ULift.moduleEquiv : ULift.{z,w} M ≃ₗ[R] M).toLinearMap)
  map_lie' := by
    intro x m
    apply ULift.ext
    exact f.map_lie x m.down

@[simp]
theorem uliftAt_up (f : M →ₗ⁅R,L⁆ N) (m : M) :
    uliftAt f (ULift.up m) = ULift.up (f m) := rfl

/-- Lifting the identity between two heights is the equivariant height comparison. -/
theorem uliftAt_id :
    (uliftAt (LieModuleHom.id : M →ₗ⁅R,L⁆ M) :
      ULift.{z} M →ₗ⁅R,L⁆ ULift.{t} M) =
        (ULift.lieModuleHeightEquiv R L M).toLieModuleHom := by
  apply LieModuleHom.ext
  intro m
  rfl

/-- A composite may pass through any independent intermediate coefficient height. -/
theorem uliftAt_comp (g : N →ₗ⁅R,L⁆ P) (f : M →ₗ⁅R,L⁆ N) :
    (uliftAt (g.comp f) : ULift.{z} M →ₗ⁅R,L⁆ ULift.{t} P) =
      (uliftAt g : ULift.{z'} N →ₗ⁅R,L⁆ ULift.{t} P).comp
        (uliftAt f : ULift.{z} M →ₗ⁅R,L⁆ ULift.{z'} N) := by
  apply LieModuleHom.ext
  intro m
  rfl

/-- Changing either coefficient height commutes with the lifted coefficient map. -/
theorem uliftAt_height (f : M →ₗ⁅R,L⁆ N) :
    (ULift.lieModuleHeightEquiv R L N : ULift.{z'} N ≃ₗ⁅R,L⁆ ULift.{t'} N).toLieModuleHom.comp
        (uliftAt f : ULift.{z} M →ₗ⁅R,L⁆ ULift.{z'} N) =
      (uliftAt f : ULift.{t} M →ₗ⁅R,L⁆ ULift.{t'} N).comp
        (ULift.lieModuleHeightEquiv R L M : ULift.{z} M ≃ₗ⁅R,L⁆ ULift.{t} M).toLieModuleHom := by
  apply LieModuleHom.ext
  intro m
  rfl

/-- Flattening both coefficient lifts commutes with a twice-lifted coefficient map. -/
theorem uliftAt_flatten (f : M →ₗ⁅R,L⁆ N) :
    (ULift.flattenLieModuleEquiv L N R :
      ULift.{t'} (ULift.{z'} N) ≃ₗ⁅R,L⁆ ULift.{max z' t'} N).toLieModuleHom.comp
        (uliftAt (uliftAt f : ULift.{z} M →ₗ⁅R,L⁆ ULift.{z'} N) :
          ULift.{t} (ULift.{z} M) →ₗ⁅R,L⁆ ULift.{t'} (ULift.{z'} N)) =
      (uliftAt f : ULift.{max z t} M →ₗ⁅R,L⁆ ULift.{max z' t'} N).comp
        (ULift.flattenLieModuleEquiv L M R).toLieModuleHom := by
  apply LieModuleHom.ext
  intro m
  rfl

end LieModuleHom

namespace LieHom

variable {R : Type u} [CommRing R]
  {L : Type v} [LieRing L] [LieAlgebra R L]
  {L' : Type v'} [LieRing L'] [LieAlgebra R L']
  {M : Type w} [AddCommGroup M] [Module R M] [LieRingModule L M]
  {N : Type w'} [AddCommGroup N] [Module R N] [LieRingModule L' N]

/-- Lift an intertwiner along a Lie map, using the native pulled-back target action. -/
def jointULiftMap (f : L →ₗ⁅R⁆ L') (g : M →ₗ[R] N)
    (hg : ∀ x m, g ⁅x, m⁆ = ⁅f x, g m⁆) :
    letI : LieRingModule L (ULift.{z'} N) := LieRingModule.compLieHom (ULift.{z'} N) f
    ULift.{z} M →ₗ⁅R,L⁆ ULift.{z'} N := by
  letI : LieRingModule L (ULift.{z'} N) := LieRingModule.compLieHom (ULift.{z'} N) f
  exact
    { toLinearMap := (ULift.moduleEquiv : ULift.{z'} N ≃ₗ[R] N).symm.toLinearMap.comp
        (g.comp (ULift.moduleEquiv : ULift.{z} M ≃ₗ[R] M).toLinearMap)
      map_lie' := by
        intro x m
        apply ULift.ext
        exact hg x m.down }

@[simp]
theorem jointULiftMap_up (f : L →ₗ⁅R⁆ L') (g : M →ₗ[R] N)
    (hg : ∀ x m, g ⁅x, m⁆ = ⁅f x, g m⁆) (m : M) :
    letI : LieRingModule L (ULift.{z'} N) := LieRingModule.compLieHom (ULift.{z'} N) f
    jointULiftMap f g hg (ULift.up m : ULift.{z} M) = (ULift.up (g m) : ULift.{z'} N) := rfl

/-- The lifted intertwiner retains its original Lie action equation. -/
theorem jointULiftMap_lie (f : L →ₗ⁅R⁆ L') (g : M →ₗ[R] N)
    (hg : ∀ x m, g ⁅x, m⁆ = ⁅f x, g m⁆) (x : L) (m : ULift.{z} M) :
    letI : LieRingModule L (ULift.{z'} N) := LieRingModule.compLieHom (ULift.{z'} N) f
    jointULiftMap f g hg ⁅x, m⁆ = ⁅x, jointULiftMap f g hg m⁆ := by
  letI : LieRingModule L (ULift.{z'} N) := LieRingModule.compLieHom (ULift.{z'} N) f
  exact (jointULiftMap f g hg).map_lie x m

/-- Joint Lie/coefficient maps commute with independent changes of both coefficient heights. -/
theorem jointULiftMap_height (f : L →ₗ⁅R⁆ L') (g : M →ₗ[R] N)
    (hg : ∀ x m, g ⁅x, m⁆ = ⁅f x, g m⁆) (m : ULift.{z} M) :
    letI : LieRingModule L (ULift.{z'} N) := LieRingModule.compLieHom (ULift.{z'} N) f
    letI : LieRingModule L (ULift.{t'} N) := LieRingModule.compLieHom (ULift.{t'} N) f
    (jointULiftMap f g hg : ULift.{t} M →ₗ⁅R,L⁆ ULift.{t'} N)
        ((ULift.lieModuleHeightEquiv R L M : ULift.{z} M ≃ₗ⁅R,L⁆ ULift.{t} M) m) =
      (ULift.lieModuleHeightEquiv R L' N : ULift.{z'} N ≃ₗ⁅R,L'⁆ ULift.{t'} N)
        ((jointULiftMap f g hg : ULift.{z} M →ₗ⁅R,L⁆ ULift.{z'} N) m) := rfl

end LieHom
