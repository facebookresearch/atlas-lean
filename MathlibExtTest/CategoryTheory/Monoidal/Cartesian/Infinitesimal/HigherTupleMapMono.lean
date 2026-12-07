/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleMapMono
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic

/-! # Monicity on cubic infinitesimal tuples

Projection from `ℤ × ZMod 8` loses the integer summand, but a cubic infinitesimal
coordinate has zero integer component. Reduction from `ZMod 8` to `ZMod 4`, on the
other hand, identifies the distinct cubic tuples `(2,2)` and `(2,6)`.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped CommRingObj RingObj

namespace HigherTupleMapMonoTests

attribute [local instance] PointwiseRingTest.typeCommRingObj

private def asInternal {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :
    CommRingObjCat.mk A ⟶ CommRingObjCat.mk B where
  hom := ↾fun x ↦ f x
  isRingHom :=
    { zero_hom := by apply ConcreteCategory.hom_ext; exact fun _ ↦ f.map_zero
      one_hom := by apply ConcreteCategory.hom_ext; exact fun _ ↦ f.map_one
      add_hom := by apply ConcreteCategory.hom_ext; exact fun p ↦ f.map_add p.1 p.2
      mul_hom := by apply ConcreteCategory.hom_ext; exact fun p ↦ f.map_mul p.1 p.2 }

private abbrev A := ℤ × ZMod 8
private abbrev B := ZMod 8
private abbrev E := ZMod 4
private abbrev P := 𝟙_ Type
private def projection : CommRingObjCat.mk A ⟶ CommRingObjCat.mk B :=
  asInternal (RingHom.snd ℤ B)
private def reduction : CommRingObjCat.mk B ⟶ CommRingObjCat.mk E :=
  asInternal (ZMod.castHom (by decide : 4 ∣ 8) E)

/-- The original carrier projection forgets distinct integers. -/
example : ¬ Mono projection.hom := by
  intro h
  let _ : Mono projection.hom := h
  let one : P ⟶ A := ↾fun _ ↦ (1, 0)
  let zero : P ⟶ A := ↾fun _ ↦ (0, 0)
  have same : one ≫ projection.hom = zero ≫ projection.hom := rfl
  have h' := (cancel_mono projection.hom).mp same
  exact (one_ne_zero : (1 : ℤ) ≠ 0)
    (congrArg (fun q : P ⟶ A ↦ (q PUnit.unit).1) h')

private theorem zero_int_coordinate {T : Type} (p : T ⟶ higherInfinitesimalsTuple A 2 2)
    (i : Fin 2) (t : T) : ((p ≫ coord A 2 2 i) t).1 = 0 := by
  let a : T ⟶ A := p ≫ coord A 2 2 i
  have h := prod_coord A 2 2 p (fun _ ↦ i)
  rw [Fin.prod_univ_three] at h
  let read (q : T ⟶ A) : ℤ := (q t).1
  have hTriple : a * a * a = 0 := h
  have hAt : (a t).1 * (a t).1 * (a t).1 = 0 := congrArg read hTriple
  have hCube : (a t).1 ^ (3 : ℕ) = 0 := by
    simpa only [pow_succ, pow_zero, one_mul] using hAt
  exact eq_zero_of_pow_eq_zero hCube

private theorem projectionTupleMono : Mono (map 2 2 projection) := by
  refine ⟨fun {T} x y h ↦ ?_⟩
  apply higherInfinitesimalsTuple.hom_ext A 2 2
  intro i
  apply ConcreteCategory.hom_ext
  intro t
  apply Prod.ext
  · exact (zero_int_coordinate x i t).trans (zero_int_coordinate y i t).symm
  · have hProject (p : T ⟶ higherInfinitesimalsTuple A 2 2) :
        (p ≫ map 2 2 projection) ≫ coord B 2 2 i = (p ≫ coord A 2 2 i) ≫ projection.hom := by
      rw [Category.assoc, map_coord, ← Category.assoc]
    have hCoord := congrArg (fun q : T ⟶ higherInfinitesimalsTuple B 2 2 ↦
      q ≫ coord B 2 2 i) h
    exact congrArg (fun q : T ⟶ B ↦ q t) ((hProject x).symm.trans (hCoord.trans (hProject y)))

/-- Monicity on the actual tuples excludes nonzero nilpotents in the stage kernel. -/
example (T : Type) (a : T ⟶ A) (ha : a ≫ projection.hom = 0) (hnil : IsNilpotent a) : a = 0 :=
  (mono_map_iff_no_nilpotent_kernel (k := 2) (n := 2) (by decide) (by decide) projection).mp
    projectionTupleMono T a ha hnil

private def value (raised : Bool) (i : Fin 2) : B := if i = 1 ∧ raised = true then 6 else 2

private theorem cubics (raised : Bool) (i j l : Fin 2) :
    value raised i * value raised j * value raised l = 0 :=
  (by decide : ∀ (b : Bool) (i j l : Fin 2), value b i * value b j * value b l = 0) raised i j l

private def positiveEntries (i : Fin 2) : P ⟶ A := ↾fun _ ↦ (0, value true i)

private theorem positiveWords (w : Fin 3 → Fin 2) : (∏ j, positiveEntries (w j)) = 0 := by
  rw [Fin.prod_univ_three]
  apply ConcreteCategory.hom_ext
  intro t
  apply Prod.ext
  · change (0 : ℤ) * 0 * 0 = 0
    simp only [zero_mul]
  · exact cubics true (w 0) (w 1) (w 2)

private def positivePoint : P ⟶ higherInfinitesimalsTuple A 2 2 :=
  lift A 2 2 positiveEntries positiveWords

/-- The native point has a nonzero square, even after projecting to the residue ring. -/
example : (((positivePoint ≫ map 2 2 projection) ≫ coord B 2 2 (1 : Fin 2)) ^ (2 : ℕ))
    PUnit.unit = (4 : B) := by
  rw [Category.assoc, map_coord, ← Category.assoc, positivePoint, lift_coord]
  rfl

/-- The source coordinate itself is not square-zero. -/
example : (positivePoint ≫ coord A 2 2 (1 : Fin 2)) ^ (2 : ℕ) ≠ 0 := by
  intro h
  rw [positivePoint, lift_coord] at h
  have he := congrArg (fun q : P ⟶ A ↦ (q PUnit.unit).2) h
  exact (by decide : (4 : B) ≠ 0) he

example : (positivePoint ≫ coord A 2 2 (1 : Fin 2)) ^ (3 : ℕ) = 0 :=
  coord_pow A 2 2 positivePoint (1 : Fin 2)

private def entries (raised : Bool) (i : Fin 2) : P ⟶ B := ↾fun _ ↦ value raised i

private theorem words (raised : Bool) (w : Fin 3 → Fin 2) : (∏ j, entries raised (w j)) = 0 := by
  rw [Fin.prod_univ_three]
  exact ConcreteCategory.hom_ext _ _ (fun _ ↦ cubics raised (w 0) (w 1) (w 2))

private def point (raised : Bool) : P ⟶ higherInfinitesimalsTuple B 2 2 :=
  lift B 2 2 (entries raised) (words raised)

private theorem point_read (raised : Bool) (i : Fin 2) :
    (point raised ≫ coord B 2 2 i) PUnit.unit = value raised i :=
  ConcreteCategory.congr_hom (lift_coord B 2 2 (entries raised) (words raised) i) PUnit.unit

private theorem different : point false ≠ point true := by
  intro h
  have he := congrArg (fun q : P ⟶ higherInfinitesimalsTuple B 2 2 ↦
    (q ≫ coord B 2 2 (1 : Fin 2)) PUnit.unit) h
  exact (by decide : (2 : B) ≠ 6) ((point_read false 1).symm.trans
    (he.trans (point_read true 1)))

private theorem image_coordinate (raised : Bool) (i : Fin 2) :
    (point raised ≫ map 2 2 reduction) ≫ coord E 2 2 i = (↾fun _ ↦ (2 : E)) := by
  rw [Category.assoc, map_coord, ← Category.assoc, point, lift_coord]
  apply ConcreteCategory.hom_ext
  intro t
  change ZMod.castHom (by decide : 4 ∣ 8) E (value raised i) = (2 : E)
  cases raised <;> fin_cases i <;> decide

/-- The two independently constructed native points collide after the actual ring reduction. -/
example : ¬ Mono (map 2 2 reduction) := by
  intro h
  let _ : Mono (map 2 2 reduction) := h
  apply different
  apply (cancel_mono (map 2 2 reduction)).mp
  apply higherInfinitesimalsTuple.hom_ext E 2 2
  intro i
  exact (image_coordinate false i).trans (image_coordinate true i).symm

/-! At positive order the empty tuple has no coordinates. At order zero the
one-letter words force each of the two coordinates to vanish. Both mechanisms
make the tuple map monic for the same reduction that has a cubic collision. -/

private def boundaryZero (K : Type) [CommRing K] (k n : ℕ) (T : Type) :
    T ⟶ higherInfinitesimalsTuple K k n :=
  lift K k n (fun _ ↦ 0) (fun _ ↦ Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (k + 1))) rfl)

private theorem emptyTuple_eq {K T : Type} [CommRing K]
    (x y : T ⟶ higherInfinitesimalsTuple K 2 0) : x = y :=
  higherInfinitesimalsTuple.hom_ext K 2 0 (fun i ↦ Fin.elim0 i)

private theorem orderZero_coordinate {K T : Type} [CommRing K]
    (x : T ⟶ higherInfinitesimalsTuple K 0 2) (i : Fin 2) : x ≫ coord K 0 2 i = 0 := by
  have h := prod_coord K 0 2 x (fun _ ↦ i)
  change (∏ _ : Fin 1, x ≫ coord K 0 2 i) = 0 at h
  exact (Fin.prod_univ_one (fun _ ↦ x ≫ coord K 0 2 i)).symm.trans h

private theorem orderZeroTuple_eq {K T : Type} [CommRing K]
    (x y : T ⟶ higherInfinitesimalsTuple K 0 2) : x = y :=
  higherInfinitesimalsTuple.hom_ext K 0 2 fun i ↦
    (orderZero_coordinate x i).trans (orderZero_coordinate y i).symm

/-- The empty tuple exists and is unique on both sides of the reduction at every stage. -/
example (T : Type) : (∃! _x : T ⟶ higherInfinitesimalsTuple B 2 0, True) ∧
    (∃! _y : T ⟶ higherInfinitesimalsTuple E 2 0, True) :=
  ⟨⟨boundaryZero B 2 0 T, trivial, fun x _ ↦ emptyTuple_eq x _⟩,
    ⟨boundaryZero E 2 0 T, trivial, fun y _ ↦ emptyTuple_eq y _⟩⟩

/-- With two labels and order zero there is still exactly one point at every stage. -/
example (T : Type) : (∃! _x : T ⟶ higherInfinitesimalsTuple B 0 2, True) ∧
    (∃! _y : T ⟶ higherInfinitesimalsTuple E 0 2, True) :=
  ⟨⟨boundaryZero B 0 2 T, trivial, fun x _ ↦ orderZeroTuple_eq x _⟩,
    ⟨boundaryZero E 0 2 T, trivial, fun y _ ↦ orderZeroTuple_eq y _⟩⟩

private def collisionKernel : P ⟶ B :=
  (point true ≫ coord B 2 2 (1 : Fin 2)) - (point false ≫ coord B 2 2 (1 : Fin 2))

private def evalResidual : (P ⟶ B) →+* B where
  toFun a := a PUnit.unit
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private theorem collisionKernel_read : collisionKernel PUnit.unit = 4 := by
  let first := point false ≫ coord B 2 2 (1 : Fin 2)
  let second := point true ≫ coord B 2 2 (1 : Fin 2)
  change evalResidual (second - first) = 4
  calc
    _ = evalResidual second - evalResidual first := map_sub evalResidual second first
    _ = value true 1 - value false 1 :=
      congrArg₂ (· - ·) (point_read true 1) (point_read false 1)
    _ = _ := by decide

private theorem collisionKernel_killed : collisionKernel ≫ reduction.hom = 0 := by
  apply ConcreteCategory.hom_ext
  rintro ⟨⟩
  change reduction.hom (collisionKernel PUnit.unit) = (0 : E)
  exact (congrArg (fun a : B ↦ reduction.hom a) collisionKernel_read).trans (by decide)

private theorem collisionKernel_square : collisionKernel ^ (2 : ℕ) = 0 := by
  apply ConcreteCategory.hom_ext
  rintro ⟨⟩
  change evalResidual (collisionKernel ^ (2 : ℕ)) = (0 : B)
  exact (map_pow evalResidual collisionKernel 2).trans
    ((congrArg (fun a : B ↦ a ^ (2 : ℕ)) collisionKernel_read).trans (by decide))

/-- The same native reduction has a nonzero nilpotent in its stage kernel. Nevertheless its
maps at empty arity and at zero order are monic, unlike at positive order and arity. -/
example : (∃ a : P ⟶ B, a ≠ 0 ∧ a ≫ reduction.hom = 0 ∧ IsNilpotent a) ∧
    Mono (map 2 0 reduction) ∧ Mono (map 0 2 reduction) ∧ ¬ Mono (map 2 2 reduction) := by
  have hne : collisionKernel ≠ 0 := by
    intro h
    have he := congrArg (fun a : P ⟶ B ↦ a PUnit.unit) h
    exact (by decide : (4 : B) ≠ 0) (collisionKernel_read.symm.trans he)
  refine ⟨⟨collisionKernel, hne, collisionKernel_killed, ⟨2, collisionKernel_square⟩⟩,
    ⟨fun x y _ ↦ emptyTuple_eq x y⟩, ⟨fun x y _ ↦ orderZeroTuple_eq x y⟩, ?_⟩
  intro h
  let _ : Mono (map 2 2 reduction) := h
  apply different
  apply (cancel_mono (map 2 2 reduction)).mp
  exact higherInfinitesimalsTuple.hom_ext E 2 2 fun i ↦
    (image_coordinate false i).trans (image_coordinate true i).symm

end HigherTupleMapMonoTests
