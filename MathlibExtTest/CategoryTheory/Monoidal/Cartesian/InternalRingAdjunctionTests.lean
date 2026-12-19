/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.InternalRingAdjunction
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! For the constant–limit adjunction on a two-point diagram of matrix rings, swapping
both matrix indices is a ring morphism. It distinguishes the two orders of multiplication
of off-diagonal matrix units in each transposition. -/

noncomputable section

open CategoryTheory Functor Limits
open scoped RingObj

namespace InternalRingAdjunctionTests

private abbrev J := Discrete Bool
private abbrev F : Type ⥤ (J ⥤ Type) := Functor.const J
private abbrev G : (J ⥤ Type) ⥤ Type := lim

private local instance : F.Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
private local instance : G.Monoidal := Functor.Monoidal.ofChosenFiniteProducts _

private abbrev q : F ⊣ G := constLimAdj
private abbrev ringAdj := q.mapRingObjAdjunction

attribute [local instance] PointwiseRingTest.typeRingObj

private abbrev A := Matrix (Fin 2) (Fin 2) ℤ
private abbrev R : RingObjCat Type := RingObjCat.mk (A : Type)
private abbrev S := F.mapRingObj.obj R
private abbrev constA := F.obj (A : Type)
private abbrev j₀ : J := Discrete.mk false
private abbrev j₁ : J := Discrete.mk true

private def E (i j : Fin 2) : A := Matrix.single i j 1
private abbrev U := E 0 1
private abbrev V := E 1 0
private abbrev switch := Equiv.swap (0 : Fin 2) 1
private abbrev perm := Matrix.reindexRingEquiv ℤ switch

private def conjugation : R ⟶ R where
  hom := ↾fun M ↦ perm M
  isRingHom :=
    { zero_hom := ConcreteCategory.hom_ext _ _ fun _ ↦ map_zero perm
      one_hom := ConcreteCategory.hom_ext _ _ fun _ ↦ map_one perm
      add_hom := ConcreteCategory.hom_ext _ _ fun p ↦ map_add perm p.1 p.2
      mul_hom := ConcreteCategory.hom_ext _ _ fun p ↦ map_mul perm p.1 p.2 }

private theorem diagonalProjection (j : J) :
    (ringAdj.unit.app R).hom ≫ limit.π constA j = 𝟙 (A : Type) := by
  change limit.lift constA (Cone.mk (A : Type) (𝟙 constA)) ≫ limit.π constA j = _
  exact limit.lift_π _ j

example : (limit.π constA j₀) ((ringAdj.unit.app R).hom U) = U ∧
    (limit.π constA j₁) ((ringAdj.unit.app R).hom U) = U := by
  let read (f : (A : Type) ⟶ (A : Type)) := f U
  exact ⟨congrArg read (diagonalProjection j₀), congrArg read (diagonalProjection j₁)⟩

private def supplied : Cone constA where
  pt := PUnit
  π :=
    { app := fun j ↦ ↾fun _ ↦ if j.as then V else U
      naturality := by
        intro i j f
        obtain rfl : i = j := IsDiscrete.eq_of_hom f
        obtain rfl : f = 𝟙 i := Subsingleton.elim _ _
        simp }

private def sectionPoint : limit constA := limit.lift constA supplied PUnit.unit

private theorem readCounit (j : J) :
    ((ringAdj.counit.app S).hom.app j) sectionPoint = (if j.as then V else U) := by
  change ((limit.lift constA supplied ≫ limit.π constA j) PUnit.unit) = _
  rw [limit.lift_π]
  rfl

example : ((ringAdj.counit.app S).hom.app j₀) sectionPoint 0 1 = 1 ∧
    ((ringAdj.counit.app S).hom.app j₁) sectionPoint 0 1 = 0 := by
  rw [readCounit, readCounit]
  exact ⟨rfl, rfl⟩

private abbrev original := F.mapRingObj.map conjugation
private abbrev transposed := ringAdj.homEquiv R S original

private theorem forwardRead (j : J) (M : A) :
    (limit.π constA j) (transposed.hom M) = perm M := by
  have h : transposed.hom ≫ limit.π constA j = original.hom.app j := by
    dsimp only [transposed]
    rw [Adjunction.homEquiv_unit]
    let σ : constA ⟶ constA := original.hom
    change ((ringAdj.unit.app R).hom ≫ limMap σ) ≫ limit.π constA j = σ.app j
    rw [Category.assoc, limMap_π σ j, ← Category.assoc, diagonalProjection]
    exact Category.id_comp (σ.app j)
  exact congrArg (fun f : (A : Type) ⟶ (A : Type) ↦ f M) h

-- The inverse input is an independently supplied ring composite using the unit.
private abbrev inverseInput : R ⟶ G.mapRingObj.obj S := conjugation ≫ ringAdj.unit.app R

private theorem inverseRead (j : J) (M : A) :
    (((ringAdj.homEquiv R S).symm inverseInput).hom.app j) M = perm M := by
  have e : ((ringAdj.homEquiv R S).symm inverseInput).hom.app j =
      conjugation.hom ≫ (ringAdj.unit.app R).hom ≫ limit.π constA j := by
    rw [Adjunction.homEquiv_counit]
    change (conjugation.hom ≫ (ringAdj.unit.app R).hom) ≫ limit.π constA j = _
    exact Category.assoc _ _ _
  rw [e, diagonalProjection, Category.comp_id]
  rfl

example : (U * V) 1 1 ≠ (V * U) 1 1 := by
  simp [Matrix.mul_apply, E, Matrix.single_apply]

example : ((limit.π constA j₀) (transposed.hom (U * V))) 0 0 = 0 ∧
    ((limit.π constA j₁) (transposed.hom (V * U))) 0 0 = 1 := by
  rw [forwardRead, forwardRead]
  change (U * V) 1 1 = 0 ∧ (V * U) 1 1 = 1
  simp [Matrix.mul_apply, E, Matrix.single_apply]

example : (((ringAdj.homEquiv R S).symm inverseInput).hom.app j₀ (U * V)) 1 1 = 1 ∧
    (((ringAdj.homEquiv R S).symm inverseInput).hom.app j₁ (V * U)) 1 1 = 0 := by
  rw [inverseRead, inverseRead]
  change (U * V) 0 0 = 1 ∧ (V * U) 0 0 = 0
  simp [Matrix.mul_apply, E, Matrix.single_apply]

example : ((ringAdj.homEquiv R S).symm transposed) = original :=
  (ringAdj.homEquiv R S).symm_apply_apply original

end InternalRingAdjunctionTests
