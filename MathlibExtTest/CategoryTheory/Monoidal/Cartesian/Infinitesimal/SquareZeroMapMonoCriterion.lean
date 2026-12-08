/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.Algebra.DualNumber
import MathlibExt.CategoryTheory.Monoidal.Cartesian.RingPointwise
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

end SquareZeroMapMonoCriterionTest

namespace SquareZeroMapMonoPresheafTest

open MonoidalCategory Opposite

private abbrev Index := Fin 2
private abbrev Presheaf := Index ⥤ Type
private abbrev K := ZMod 2
private abbrev B := DualNumber K
private abbrev Small := Matrix (Fin 2) (Fin 2) K
private abbrev Large := Matrix (Fin 2) (Fin 2) B
private abbrev includeScalar : K →+* B := TrivSqZeroExt.inlHom K K
private abbrev reduceScalar : B →+* K := (TrivSqZeroExt.fstHom K K K).toRingHom
private abbrev enter : Small →+* Large := includeScalar.mapMatrix
private abbrev reduce : Large →+* Small := reduceScalar.mapMatrix
private abbrev smallRing := RingCat.of Small
private def source : ComposableArrows RingCat 1 := ComposableArrows.mk₁ (RingCat.ofHom enter)
private def target : ComposableArrows RingCat 1 := ComposableArrows.mk₁ (𝟙 smallRing)
private def augment : source ⟶ target :=
  ComposableArrows.homMk₁ (𝟙 smallRing) (RingCat.ofHom reduce) (by ext x; rfl)
private abbrev R : Presheaf := source ⋙ forget RingCat
private abbrev S : Presheaf := target ⋙ forget RingCat
private abbrev η : R ⟶ S := Functor.whiskerRight augment (forget RingCat)
private instance : RingObj R := RingObj.ofFunctor source
private instance : RingObj S := RingObj.ofFunctor target

private instance : IsRingHom η where
  zero_hom := by
    apply NatTrans.ext
    funext i
    exact ConcreteCategory.ext_apply fun _ ↦ (augment.app i).hom.map_zero
  one_hom := by
    apply NatTrans.ext
    funext i
    exact ConcreteCategory.ext_apply fun _ ↦ (augment.app i).hom.map_one
  add_hom := by
    apply NatTrans.ext
    funext i
    exact ConcreteCategory.ext_apply fun p ↦ (augment.app i).hom.map_add p.1 p.2
  mul_hom := by
    apply NatTrans.ext
    funext i
    exact ConcreteCategory.ext_apply fun p ↦ (augment.app i).hom.map_mul p.1 p.2

private abbrev restriction : (0 : Index) ⟶ 1 := homOfLE (by decide)

private theorem global_carrier_injective : Function.Injective
    (fun a : 𝟙_ Presheaf ⟶ R ↦ a ≫ η) := by
  intro a b eq
  have same : a.app 0 PUnit.unit = b.app 0 PUnit.unit :=
    congrArg (fun z : 𝟙_ Presheaf ⟶ S ↦ z.app 0 PUnit.unit) eq
  apply NatTrans.ext
  funext i
  apply ConcreteCategory.ext_apply
  rintro ⟨⟩
  fin_cases i
  · exact same
  · have read (z : 𝟙_ Presheaf ⟶ R) : z.app 1 PUnit.unit = enter (z.app 0 PUnit.unit) :=
      NatTrans.naturality_apply z restriction PUnit.unit
    exact (read a).trans ((congrArg enter same).trans (read b).symm)

example : Function.Injective
    (fun a : 𝟙_ Presheaf ⟶ firstOrderInfinitesimals R ↦ a ≫ map η) := by
  intro a b eq
  apply firstOrderInfinitesimals.hom_ext
  apply global_carrier_injective
  simpa only [Category.assoc, map_ι] using congrArg (· ≫ ι S) eq

private abbrev Stage : Presheaf := coyoneda.obj (op (1 : Index))

example : ¬ Nonempty (𝟙_ Presheaf ⟶ Stage) := by
  rintro ⟨p⟩
  have h : (1 : Index) ⟶ 0 := p.app 0 PUnit.unit
  exact (by decide : ¬ (1 : Index) ≤ 0) (leOfHom h)

private def ε : B := TrivSqZeroExt.inr 1
private def upper (z : B) : Large := !![0, z; 0, 0]
private def lower : Large := !![0, 0; 1, 0]
private def atStage (a : Large) : Stage ⟶ R :=
  (coyonedaEquiv (F := R) (X := (1 : Index))).symm a

private def eval : (Stage ⟶ R) →+* Large where
  toFun f := f.app 1 (𝟙 (1 : Index))
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private theorem read (a : Large) : eval (atStage a) = a :=
  (coyonedaEquiv (F := R) (X := (1 : Index))).apply_symm_apply a

private theorem upper_sq (z : B) : upper z * upper z = 0 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [upper, Matrix.mul_apply, Fin.sum_univ_two]

private theorem atStage_sq (z : B) : atStage (upper z) * atStage (upper z) = 0 := by
  apply (coyonedaEquiv (F := R) (X := (1 : Index))).injective
  change eval (atStage (upper z) * atStage (upper z)) = eval 0
  rw [map_mul, read, upper_sq, map_zero]

private def disk (z : B) : Stage ⟶ firstOrderInfinitesimals R :=
  lift (atStage (upper z)) (atStage_sq z)

private theorem disk_read (z : B) : eval (disk z ≫ ι R) = upper z :=
  (congrArg eval (lift_ι (atStage (upper z)) (atStage_sq z))).trans (read (upper z))

/-- The epsilon part of the local disk coordinate lies in the augmentation ideal. Multiplying
by the lower matrix unit detects this part in different diagonal entries in the two orders. -/
example :
    (eval ((disk (1 + ε) ≫ ι R) * atStage lower) 0 0).snd = 1 ∧
    (eval (atStage lower * (disk (1 + ε) ≫ ι R)) 0 0).snd = 0 ∧
    (eval (atStage lower * (disk (1 + ε) ≫ ι R)) 1 1).snd = 1 := by
  simp only [map_mul, read, disk_read]
  exact ⟨rfl, rfl, rfl⟩

private theorem image_read (z : B) :
    ((disk z ≫ map η ≫ ι S).app 1 (𝟙 (1 : Index))) = reduce (upper z) := by
  have h : disk z ≫ map η ≫ ι S = (disk z ≫ ι R) ≫ η := by
    rw [map_ι, Category.assoc]
  rw [h]
  change reduce (eval (disk z ≫ ι R)) = _
  rw [disk_read]

/-- The common image is nonzero; the augmented map only forgets the local coefficient. -/
example : ((disk (1 + ε) ≫ map η ≫ ι S).app 1 (𝟙 (1 : Index))) 0 1 = 1 := by
  rw [image_read]
  rfl

example : ¬ Mono (map η) := by
  intro h
  let _ : Mono (map η) := h
  have same : disk (1 + ε) ≫ map η = disk 1 ≫ map η := by
    apply firstOrderInfinitesimals.hom_ext
    apply (coyonedaEquiv (F := S) (X := (1 : Index))).injective
    change ((disk (1 + ε) ≫ map η ≫ ι S).app 1 (𝟙 (1 : Index))) =
      ((disk 1 ≫ map η ≫ ι S).app 1 (𝟙 (1 : Index)))
    rw [image_read, image_read]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  have eq := (cancel_mono (map η)).mp same
  have coordEq := congrArg (fun (x : Stage ⟶ firstOrderInfinitesimals R) ↦
    (eval (x ≫ ι R) 0 1).snd) eq
  rw [disk_read, disk_read] at coordEq
  exact (by decide : (1 : K) ≠ 0) coordEq

end SquareZeroMapMonoPresheafTest
