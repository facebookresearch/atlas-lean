/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.InternalCommRingAdjunction
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Algebra.Ring.Prod

/-! The constant-diagram/limit adjunction gives a diagonal unit and two different counit
projections on a two-point diagram of rings. Its lifted transposes preserve the
actual component maps. -/

noncomputable section

open CategoryTheory Functor Limits
open scoped RingObj CommRingObj

namespace InternalCommRingAdjunctionTests

private abbrev J := Discrete Bool
private abbrev F : Type ⥤ (J ⥤ Type) := Functor.const J
private abbrev G : (J ⥤ Type) ⥤ Type := lim

private local instance : F.Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
private local instance : G.Monoidal := Functor.Monoidal.ofChosenFiniteProducts _

private abbrev q : F ⊣ G := constLimAdj
private abbrev ringAdj := q.mapCommRingObjAdjunction

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev A := ℤ × ℤ
private abbrev R : CommRingObjCat Type := CommRingObjCat.mk (A : Type)
private abbrev S := F.mapCommRingObj.obj R
private abbrev constA := F.obj (A : Type)
private abbrev j₀ : J := Discrete.mk false
private abbrev j₁ : J := Discrete.mk true

private theorem diagonalProjection (j : J) :
    (ringAdj.unit.app R).hom ≫ limit.π constA j = 𝟙 (A : Type) := by
  change limit.lift constA (Cone.mk (A : Type) (𝟙 constA)) ≫ limit.π constA j = _
  exact limit.lift_π _ j

example : (limit.π constA j₀) ((ringAdj.unit.app R).hom (2, 5)) = (2, 5) ∧
    (limit.π constA j₁) ((ringAdj.unit.app R).hom (2, 5)) = (2, 5) := by
  let eval (f : (A : Type) ⟶ (A : Type)) := f ((2, 5) : A)
  exact ⟨congrArg eval (diagonalProjection j₀), congrArg eval (diagonalProjection j₁)⟩

private def supplied : Cone constA where
  pt := PUnit
  π :=
    { app := fun j ↦ ↾fun _ ↦ if j.as then (3, 7) else (5, 11)
      naturality := by
        intro i j f
        obtain rfl : i = j := IsDiscrete.eq_of_hom f
        obtain rfl : f = 𝟙 i := Subsingleton.elim _ _
        simp }

private def sectionPoint : limit constA := limit.lift constA supplied PUnit.unit

private theorem readCounit (j : J) : ((ringAdj.counit.app S).hom.app j) sectionPoint =
    (if j.as then (3, 7) else (5, 11) : A) := by
  change ((limit.lift constA supplied ≫ limit.π constA j) PUnit.unit) = _
  rw [limit.lift_π]
  rfl

example : ((ringAdj.counit.app S).hom.app j₀) sectionPoint = (5, 11) ∧
    ((ringAdj.counit.app S).hom.app j₁) sectionPoint = (3, 7) :=
  ⟨readCounit j₀, readCounit j₁⟩

private def swap : R ⟶ R where
  hom := ↾Prod.swap
  isRingHom :=
    { zero_hom := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
      one_hom := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
      add_hom := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
      mul_hom := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl }

private def copyFirst : R ⟶ R where
  hom := ↾fun a ↦ (a.1, a.1)
  isRingHom :=
    { zero_hom := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
      one_hom := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
      add_hom := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
      mul_hom := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl }

private abbrev original := F.mapCommRingObj.map swap
private abbrev transposed := ringAdj.homEquiv R S original

example (j : J) : (limit.π constA j) (transposed.hom (2, 5)) = (5, 2) := by
  have h : transposed.hom ≫ limit.π constA j = original.hom.app j := by
    dsimp only [transposed]
    rw [Adjunction.homEquiv_unit]
    let σ : constA ⟶ constA := original.hom
    change ((ringAdj.unit.app R).hom ≫ limMap σ) ≫ limit.π constA j = σ.app j
    rw [Category.assoc, limMap_π σ j, ← Category.assoc, diagonalProjection]
    exact Category.id_comp (σ.app j)
  exact congrArg (fun f : (A : Type) ⟶ (A : Type) ↦ f ((2, 5) : A)) h

-- The inverse input is built as a actual ring composite, without transposing a forward input.
private abbrev inverseInput : R ⟶ G.mapCommRingObj.obj S := copyFirst ≫ ringAdj.unit.app R

example (j : J) : (((ringAdj.homEquiv R S).symm inverseInput).hom.app j) (7, 3) = (7, 7) := by
  have e : ((ringAdj.homEquiv R S).symm inverseInput).hom.app j =
      copyFirst.hom ≫ (ringAdj.unit.app R).hom ≫ limit.π constA j := by
    rw [Adjunction.homEquiv_counit]
    change (copyFirst.hom ≫ (ringAdj.unit.app R).hom) ≫ limit.π constA j = _
    exact Category.assoc _ _ _
  rw [e, diagonalProjection, Category.comp_id]
  rfl

example : ((ringAdj.homEquiv R S).symm transposed) = original :=
  (ringAdj.homEquiv R S).symm_apply_apply original

end InternalCommRingAdjunctionTests
