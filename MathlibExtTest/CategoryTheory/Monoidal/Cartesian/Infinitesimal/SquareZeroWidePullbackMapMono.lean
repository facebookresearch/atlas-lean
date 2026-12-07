/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroWidePullbackMapMono
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing

/-!
# Monicity and a collision in a matrix factor

In `ℤ/4 × M₂(ℤ/4)`, the square-zero elements `(2, E₀₁)` and `(2, E₁₀)` agree under
projection to `ℤ/4`. Neither their difference nor its square is square-zero. The sandwich
of the difference by the first element is nonzero, square-zero, and lies over base zero.
The actual wide disk map fails cancellation at this point.
-/

noncomputable section

open CategoryTheory Limits firstOrderInfinitesimals CartesianMonoidalCategory
open scoped RingObj Matrix

namespace SquareZeroWidePullbackMapMonoTest

attribute [local instance] PointwiseRingTest.typeRingObj

private abbrev B := ZMod 4
private abbrev A := B × Matrix (Fin 2) (Fin 2) B
private abbrev RB := RingObjCat.mk (C := Type) B
private abbrev D (X : Type) [Ring X] := firstOrderInfinitesimals X

private def internal {X Y : Type} [Ring X] [Ring Y] (f : X →+* Y) :
    RingObjCat.mk X ⟶ RingObjCat.mk Y where
  hom := TypeCat.ofHom f
  isRingHom :=
    { zero_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ f.map_zero)
      one_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ f.map_one)
      add_hom := ConcreteCategory.hom_ext _ _ (fun p ↦ f.map_add p.1 p.2)
      mul_hom := ConcreteCategory.hom_ext _ _ (fun p ↦ f.map_mul p.1 p.2) }

private abbrev slot (X : Type) : Bool → Type
  | true => X
  | false => B

private instance slotRing (X : Type) [Ring X] (i : Bool) : Ring (slot X i) := by
  cases i <;> infer_instance

private abbrev factors (X : Type) [Ring X] (i : Bool) := RingObjCat.mk (slot X i)

private def arrow {X : Type} [Ring X] (f : X →+* B) (i : Bool) : factors X i ⟶ RB := by
  cases i
  · exact 𝟙 _
  · exact internal f

private def projection {X : Type} [Ring X] (f : X →+* B) (i : Bool) :
    RingObjCat.mk X ⟶ factors X i := by
  cases i
  · exact internal f
  · exact 𝟙 _

private theorem compatible {X : Type} [Ring X] (f : X →+* B) (i : Bool) :
    (projection f i).hom ≫ (arrow f i).hom = (internal f).hom := by
  cases i
  · exact Category.comp_id _
  · exact Category.id_comp _

private def carrierLimit {X : Type} [Ring X] (f : X →+* B) :
    IsLimit (WidePullbackCone.mk (internal f).hom (fun i ↦ (projection f i).hom) (compatible f)) :=
  WidePullbackCone.IsLimit.mk _ (fun s ↦ s.π true)
    (fun s ↦ s.condition true)
    (fun s i ↦ by
      cases i
      · exact (s.condition true).trans ((s.condition false).symm.trans (Category.comp_id _))
      · exact Category.comp_id _)
    (fun s l _ h ↦ (Category.comp_id l).symm.trans (h true))

private abbrev augmentation : A →+* B := RingHom.fst B (Matrix (Fin 2) (Fin 2) B)
private abbrev m := internal (X := A) (Y := B) augmentation
private abbrev idB := RingHom.id B

private def k (i : Bool) : factors A i ⟶ factors B i := by
  cases i
  · exact 𝟙 _
  · exact m

private theorem k_over (i : Bool) : k i ≫ arrow idB i = arrow augmentation i := by
  cases i
  · exact Category.id_comp _
  · exact Category.comp_id _

private theorem m_legs (i : Bool) : m ≫ projection idB i = projection augmentation i ≫ k i := by
  cases i
  · exact (Category.comp_id m).trans (Category.comp_id m).symm
  · exact (Category.comp_id m).trans (Category.id_comp m).symm

private def x : A := (2, !![0, 1; 0, 0])
private def y : A := (2, !![0, 0; 1, 0])
private abbrev diff := x - y
private abbrev sandwich := x * diff * x

private theorem x_sq : x * x = 0 := by
  apply Prod.ext
  · decide
  · ext i j
    fin_cases i <;> fin_cases j <;> decide

private theorem y_sq : y * y = 0 := by
  apply Prod.ext
  · decide
  · ext i j
    fin_cases i <;> fin_cases j <;> decide

private theorem sandwich_sq : sandwich * sandwich = 0 := by
  calc
    sandwich * sandwich = (x * diff) * ((x * x) * (diff * x)) := by
      simp only [sandwich, mul_assoc]
    _ = 0 := by rw [x_sq, zero_mul, mul_zero]

/-- Neither the difference nor its square would give a square-zero point. -/
example : diff * diff ≠ 0 ∧ (diff * diff) * (diff * diff) ≠ 0 := by
  constructor
  · intro h
    exact (by decide : (diff * diff).2 0 0 ≠ 0) (congrArg (fun a : A ↦ a.2 0 0) h)
  · intro h
    exact (by decide : ((diff * diff) * (diff * diff)).2 0 0 ≠ 0)
      (congrArg (fun a : A ↦ a.2 0 0) h)

private def varying {X : Type} [Ring X] (a : X) (ha : a * a = 0) : Bool ⟶ D X :=
  lift (TypeCat.ofHom fun t ↦ if t then a else 0) (by
    apply ConcreteCategory.hom_ext
    intro t
    change (if t then a else 0) * (if t then a else 0) = 0
    cases t <;> simp [ha])

private abbrev point := varying sandwich sandwich_sq
private abbrev zeroAt (X : Type) [Ring X] : Bool ⟶ D X := toUnit Bool ≫ zero X

private theorem selected_image (a : A) (ha : a * a = 0) :
    varying a ha ≫ map (k true).hom = varying a.1 (congrArg Prod.fst ha) := by
  apply firstOrderInfinitesimals.hom_ext
  simp only [Category.assoc, map_ι, varying, lift_ι_assoc, lift_ι]
  apply ConcreteCategory.hom_ext
  intro t
  cases t <;> rfl

/-- The factor disk map sends distinct points to the same varying base point, with value `2`
at `true`. Both images use the actual factor map. -/
example : varying x x_sq ≠ varying y y_sq ∧
    varying x x_sq ≫ map (k true).hom = varying (2 : B) (by decide) ∧
    varying y y_sq ≫ map (k true).hom = varying (2 : B) (by decide) := by
  refine ⟨?_, selected_image x x_sq, selected_image y y_sq⟩
  intro h
  have h' := congrArg (fun p : Bool ⟶ D A ↦ ((p ≫ ι A) true).2 0 1) h
  simp only [varying, lift_ι, TypeCat.ofHom_apply, ite_true] at h'
  exact (by decide : x.2 0 1 ≠ y.2 0 1) h'

private theorem sandwich_image : point ≫ map m.hom = zeroAt B := by
  apply firstOrderInfinitesimals.hom_ext
  rw [Category.assoc, map_ι, toUnit_zero_ι]
  simp only [point, varying, lift_ι_assoc]
  apply ConcreteCategory.hom_ext
  intro t
  cases t <;> rfl

private theorem point_ne_zero : point ≠ zeroAt A := by
  intro h
  have h' := congrArg (fun p : Bool ⟶ D A ↦ ((p ≫ ι A) true).2 0 1) h
  rw [toUnit_zero_ι] at h'
  simp only [point, varying, lift_ι, TypeCat.ofHom_apply, ite_true] at h'
  exact (by decide : sandwich.2 0 1 ≠ 0) h'

/-- The actual wide disk map fails cancellation over zero. The other factor reads zero
on this witness, via the native disk-wide-pullback comparison. -/
example : ¬ Mono (map m.hom) ∧
    point ≫ (diskWidePullbackIso (compatible augmentation) (carrierLimit augmentation)).hom ≫
      WidePullback.π (fun i ↦ map (arrow augmentation i).hom) false = zeroAt B := by
  constructor
  · intro h
    have e : point ≫ map m.hom = zeroAt A ≫ map m.hom := by
      simpa only [zeroAt, Category.assoc, firstOrderInfinitesimals.zero_map] using sandwich_image
    exact point_ne_zero ((cancel_mono (map m.hom)).mp e)
  · rw [diskWidePullbackIso_hom_π]
    exact sandwich_image

/-- The theorem applies to these actual limit cones and the actual fixed-base map. -/
example : Mono (map m.hom) ↔ ∀ i, Mono (map (k i).hom) :=
  mono_diskWidePullbackMap_iff (compatible augmentation) (compatible idB)
    (carrierLimit augmentation) (carrierLimit idB) k k_over m (Category.comp_id _) m_legs

end SquareZeroWidePullbackMapMonoTest
