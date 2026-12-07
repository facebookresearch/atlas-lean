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
import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroMapMonoCriterion
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing

/-!
# Disk monicity for projections from noncommutative product rings

Projection onto a matrix ring forgets a reduced factor without identifying square-zero
points, although it is not monic on carriers. Replacing the reduced factor by `ℤ/4` gives
a nonzero square-zero kernel point, so the actual disk map fails cancellation.
-/

noncomputable section

open CategoryTheory Limits firstOrderInfinitesimals CartesianMonoidalCategory
open scoped RingObj Matrix

namespace SquareZeroMapMonoCriterionTest

attribute [local instance] PointwiseRingTest.typeRingObj

private abbrev M := Matrix (Fin 2) (Fin 2) (ZMod 2)
private abbrev D (A : Type) [Ring A] := firstOrderInfinitesimals A

private def internal {X Y : Type} [Ring X] [Ring Y] (f : X →+* Y) :
    RingObjCat.mk X ⟶ RingObjCat.mk Y where
  hom := TypeCat.ofHom f
  isRingHom :=
    { zero_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ f.map_zero)
      one_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ f.map_one)
      add_hom := ConcreteCategory.hom_ext _ _ (fun p ↦ f.map_add p.1 p.2)
      mul_hom := ConcreteCategory.hom_ext _ _ (fun p ↦ f.map_mul p.1 p.2) }

private abbrev projection (B : Type) [Ring B] :=
  internal (X := M × B) (Y := M) (RingHom.fst M B)

private def varying {A : Type} [Ring A] (a : A) (ha : a * a = 0) : Bool ⟶ D A :=
  lift (TypeCat.ofHom fun t ↦ if t then a else 0) (by
    apply ConcreteCategory.hom_ext
    intro t
    change (if t then a else 0) * (if t then a else 0) = 0
    cases t <;> simp [ha])

private abbrev zeroAt (A : Type) [Ring A] : Bool ⟶ D A := toUnit Bool ≫ zero A

namespace ReducedFactor

private abbrev B := ZMod 2
private abbrev p := projection B

private theorem disk_mono : Mono (map p.hom) := by
  constructor
  intro T x y h
  apply firstOrderInfinitesimals.hom_ext
  have h' : (x ≫ ι (M × B)) ≫ p.hom = (y ≫ ι (M × B)) ≫ p.hom := by
    simpa only [Category.assoc, map_ι] using congrArg (· ≫ ι M) h
  apply ConcreteCategory.hom_ext
  intro t
  have first := congrArg (fun f : T ⟶ M ↦ f t) h'
  have square (v : T ⟶ D (M × B)) : ((v ≫ ι (M × B)) t).2 = 0 := by
    have hsq := congrArg (fun f : T ⟶ M × B ↦ (f t).2) (comp_ι_mul_comp_ι _ v)
    have hred : ∀ b : B, b * b = 0 → b = 0 := by decide
    exact hred _ hsq
  exact Prod.ext first ((square x).trans (square y).symm)

/-- The matrix projection is monic on the native disks at arbitrary stages, independently
of the criterion, but fails carrier cancellation already at a Boolean stage. -/
example : Mono (map p.hom) ∧ ¬ Mono p.hom := by
  refine ⟨disk_mono, ?_⟩
  intro h
  let c : Bool ⟶ M × B := TypeCat.ofHom fun t ↦ (0, if t then 1 else 0)
  let z : Bool ⟶ M × B := 0
  have same : c ≫ p.hom = z ≫ p.hom := by
    apply ConcreteCategory.hom_ext
    intro t
    rfl
  have he := congrArg (fun f : Bool ⟶ M × B ↦ (f true).2) ((cancel_mono p.hom).mp same)
  exact (by decide : (1 : B) ≠ 0) he

private def upper : M := !![0, 1; 0, 0]

private theorem upper_sq : upper * upper = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private abbrev uPoint := varying ((upper, 0) : M × B) (Prod.ext upper_sq (zero_mul _))

/-- The native disk map retains the genuinely nonzero nilpotent matrix coordinate. -/
example : ((uPoint ≫ map p.hom) ≫ ι M) true = upper ∧ ((uPoint ≫ map p.hom) ≫ ι M) true ≠ 0 := by
  simp only [Category.assoc, map_ι, uPoint, varying, lift_ι_assoc]
  refine ⟨rfl, ?_⟩
  intro h
  have he := congrArg (fun m : M ↦ m 0 1) h
  exact (by decide : (1 : ZMod 2) ≠ 0) he

/-- The criterion reads the absence of nonzero nilpotent kernel points at every stage. -/
example (T : Type) (d : T ⟶ M × B) (hk : d ≫ p.hom = 0) (hn : IsNilpotent d) : d = 0 :=
  (mono_map_iff_no_nonzero_nilpotent_kernel p).mp disk_mono T d hk hn

end ReducedFactor

namespace NilpotentFactor

private abbrev B := ZMod 4
private abbrev p := projection B
private abbrev witness := varying ((0, 2) : M × B) (Prod.ext (zero_mul _) (by decide))

/-- A nonzero kernel point collides with the native disk zero under the actual projection. -/
example : ¬ Mono (map p.hom) := by
  intro h
  have same : witness ≫ map p.hom = zeroAt (M × B) ≫ map p.hom := by
    apply firstOrderInfinitesimals.hom_ext
    simp only [Category.assoc, map_ι, witness, varying, lift_ι_assoc, zeroAt, zero_ι_assoc]
    apply ConcreteCategory.hom_ext
    intro t
    cases t <;> rfl
  have he := congrArg (fun f : Bool ⟶ D (M × B) ↦ ((f ≫ ι (M × B)) true).2)
    ((cancel_mono (map p.hom)).mp same)
  rw [toUnit_zero_ι] at he
  simp only [witness, varying, lift_ι, TypeCat.ofHom_apply, ite_true] at he
  exact (by decide : (2 : B) ≠ 0) he

end NilpotentFactor

namespace NonnilpotentDifference

private abbrev B := ZMod 2
private abbrev A := M × B
private abbrev discardMatrix := internal (X := A) (Y := B) (RingHom.snd M B)

private abbrev upper := ReducedFactor.upper
private def lower : M := !![0, 0; 1, 0]

private theorem lower_sq : lower * lower = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private abbrev matrixPoint (m : M) (hm : m * m = 0) : Bool ⟶ D A :=
  varying (m, 0) (Prod.ext hm (zero_mul _))

private abbrev upperPoint := matrixPoint upper ReducedFactor.upper_sq
private abbrev lowerPoint := matrixPoint lower lower_sq

private theorem coord (m : M) (hm : m * m = 0) :
    (matrixPoint m hm ≫ ι A) true = (m, 0) := by
  simp only [matrixPoint, varying, lift_ι, TypeCat.ofHom_apply, ite_true]

private theorem forget_matrix (m : M) (hm : m * m = 0) :
    matrixPoint m hm ≫ map discardMatrix.hom = zeroAt B := by
  apply firstOrderInfinitesimals.hom_ext
  rw [Category.assoc, map_ι, toUnit_zero_ι]
  simp only [matrixPoint, varying, lift_ι_assoc]
  apply ConcreteCategory.hom_ext
  intro t
  cases t <;> rfl

/-- The original coordinates distinguish the two square-zero matrix units, although the
actual disk map forgetting their matrix factor identifies the two points. -/
example : upperPoint ≠ lowerPoint ∧
    upperPoint ≫ map discardMatrix.hom = lowerPoint ≫ map discardMatrix.hom ∧
    (upperPoint ≫ ι A) true = (upper, 0) ∧ (lowerPoint ≫ ι A) true = (lower, 0) := by
  refine ⟨?_, (forget_matrix _ _).trans (forget_matrix _ _).symm, coord _ _, coord _ _⟩
  intro h
  have he := congrArg (fun f : Bool ⟶ D A ↦ (f ≫ ι A) true) h
  rw [coord, coord] at he
  exact (by decide : (1 : B) ≠ 0) (congrArg (fun a : A ↦ a.1 0 1) he)

private abbrev difference : Bool ⟶ A := (upperPoint ≫ ι A) - (lowerPoint ≫ ι A)

private def evaluate (t : Bool) : (Bool ⟶ A) →+* A where
  toFun f := f t
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private abbrev matrixAtTrue : (Bool ⟶ A) →+* M := (RingHom.fst M B).comp (evaluate true)

private theorem projected_square : (matrixAtTrue difference) ^ 2 = 1 := by
  have h : matrixAtTrue difference = upper - lower := by
    simp only [difference, map_sub]
    change ((upperPoint ≫ ι A) true).1 - ((lowerPoint ≫ ι A) true).1 = upper - lower
    rw [coord, coord]
  rw [h]
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- The difference of the colliding square-zero points lies in the kernel but is not
nilpotent: its projection at `true` has square the identity matrix. -/
example : difference ≫ discardMatrix.hom = 0 ∧ ¬ IsNilpotent difference := by
  constructor
  · apply ConcreteCategory.hom_ext
    intro t
    change (evaluate t difference).2 = 0
    simp only [difference, map_sub]
    change (((upperPoint ≫ ι A) t - (lowerPoint ≫ ι A) t).2 : B) = 0
    simp only [varying, lift_ι, TypeCat.ofHom_apply]
    cases t <;> decide
  · intro h
    obtain ⟨n, hn⟩ := h.map matrixAtTrue
    have h₁ : (1 : M) ^ n = 0 := by
      rw [← projected_square, ← pow_mul, Nat.mul_comm 2 n, pow_mul, hn,
        zero_pow (by decide : (2 : ℕ) ≠ 0)]
    exact one_ne_zero (by simpa only [one_pow] using h₁)

end NonnilpotentDifference

end SquareZeroMapMonoCriterionTest
