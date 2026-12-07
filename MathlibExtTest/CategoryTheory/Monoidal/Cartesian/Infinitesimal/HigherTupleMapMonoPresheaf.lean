/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleMapMono
import MathlibExt.CategoryTheory.Monoidal.Cartesian.RingPointwise
import Mathlib.Algebra.DualNumber
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic

/-!
# A higher tuple collision invisible to global points

On the two-object chain, the scalar inclusion into dual numbers is the restriction map of
an internal commutative ring. Augmentation is injective on global elements, since a global
section must come from the scalar end of the chain. The smaller representable stage admits
an extra square-zero coordinate which augmentation kills.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite higherInfinitesimalsTuple
open scoped CommRingObj RingObj

namespace HigherTupleMapMonoPresheafTests

private abbrev Index := Fin 2
private abbrev Presheaf := Index ⥤ Type
private abbrev K := ZMod 8
private abbrev D := DualNumber K
private abbrev scalar : K →+* D := TrivSqZeroExt.inlHom K K
private abbrev augmentation : D →+* K := (TrivSqZeroExt.fstHom K K K).toRingHom
private abbrev scalarRing := CommRingCat.of K

private def source : ComposableArrows CommRingCat 1 :=
  ComposableArrows.mk₁ (CommRingCat.ofHom scalar)

private def target : ComposableArrows CommRingCat 1 :=
  ComposableArrows.mk₁ (𝟙 scalarRing)

private def reduce : source ⟶ target :=
  ComposableArrows.homMk₁ (𝟙 scalarRing) (CommRingCat.ofHom augmentation) (by
    ext x
    rfl)

private abbrev R : Presheaf := source ⋙ forget CommRingCat
private abbrev S : Presheaf := target ⋙ forget CommRingCat
private abbrev η : R ⟶ S := Functor.whiskerRight reduce (forget CommRingCat)

private instance : CommRingObj R := CommRingObj.ofFunctor source
private instance : CommRingObj S := CommRingObj.ofFunctor target

private def augmentationMap : CommRingObjCat.mk R ⟶ CommRingObjCat.mk S where
  hom := η
  isRingHom :=
    { zero_hom := by
        apply NatTrans.ext
        funext i
        apply ConcreteCategory.hom_ext
        intro x
        exact (reduce.app i).hom.map_zero
      one_hom := by
        apply NatTrans.ext
        funext i
        apply ConcreteCategory.hom_ext
        intro x
        exact (reduce.app i).hom.map_one
      add_hom := by
        apply NatTrans.ext
        funext i
        apply ConcreteCategory.hom_ext
        intro x
        exact (reduce.app i).hom.map_add x.1 x.2
      mul_hom := by
        apply NatTrans.ext
        funext i
        apply ConcreteCategory.hom_ext
        intro x
        exact (reduce.app i).hom.map_mul x.1 x.2 }

private abbrev restriction : (0 : Index) ⟶ 1 := homOfLE (by decide)

private theorem global_carrier_injective : Function.Injective
    (fun a : 𝟙_ Presheaf ⟶ R ↦ a ≫ augmentationMap.hom) := by
  intro a b equal
  have atZero : a.app 0 PUnit.unit = b.app 0 PUnit.unit :=
    congrArg (fun z : 𝟙_ Presheaf ⟶ S ↦ z.app 0 PUnit.unit) equal
  apply NatTrans.ext
  funext i
  apply ConcreteCategory.hom_ext
  rintro ⟨⟩
  fin_cases i
  · exact atZero
  · have read (z : 𝟙_ Presheaf ⟶ R) : z.app 1 PUnit.unit = scalar (z.app 0 PUnit.unit) :=
      NatTrans.naturality_apply z restriction PUnit.unit
    exact (read a).trans ((congrArg scalar atZero).trans (read b).symm)

/-- The native induced map on cubic tuples is injective on global points. -/
example : Function.Injective (fun a : 𝟙_ Presheaf ⟶ higherInfinitesimalsTuple R 2 2 ↦
    a ≫ map 2 2 augmentationMap) := by
  intro a b equal
  apply higherInfinitesimalsTuple.hom_ext R 2 2
  intro i
  apply global_carrier_injective
  have read := congrArg (fun z : 𝟙_ Presheaf ⟶ higherInfinitesimalsTuple S 2 2 ↦
    z ≫ coord S 2 2 i) equal
  have component (z : 𝟙_ Presheaf ⟶ higherInfinitesimalsTuple R 2 2) :
      (z ≫ map 2 2 augmentationMap) ≫ coord S 2 2 i =
        (z ≫ coord R 2 2 i) ≫ augmentationMap.hom := by
    rw [Category.assoc, map_coord, ← Category.assoc]
  exact (component a).symm.trans (read.trans (component b))

private abbrev Stage : Presheaf := coyoneda.obj (op (1 : Index))
private abbrev ε : D := TrivSqZeroExt.inr 1

/-- The stage cannot have a global point: its value at zero consists of arrows `1 ⟶ 0`. -/
example : ¬ Nonempty (𝟙_ Presheaf ⟶ Stage) := by
  rintro ⟨p⟩
  have h : (1 : Index) ⟶ 0 := p.app 0 PUnit.unit
  exact (by decide : ¬ (1 : Index) ≤ 0) (leOfHom h)

private def direction : Stage ⟶ R := (coyonedaEquiv (F := R) (X := (1 : Index))).symm ε

private theorem direction_read : direction.app 1 (𝟙 (1 : Index)) = ε :=
  (coyonedaEquiv (F := R) (X := (1 : Index))).apply_symm_apply ε

private def evalSource : (Stage ⟶ R) →+* D where
  toFun f := f.app 1 (𝟙 (1 : Index))
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private theorem direction_distinct : direction ≠ 0 := by
  intro h
  have eq : ε = 0 := direction_read.symm.trans ((congrArg evalSource h).trans evalSource.map_zero)
  have hs : (1 : K) = 0 := congrArg (fun x : D ↦ x.snd) eq
  exact (by decide : (1 : K) ≠ 0) hs

private theorem direction_killed : direction ≫ augmentationMap.hom = 0 := by
  apply (coyonedaEquiv (F := S) (X := (1 : Index))).injective
  change augmentation (direction.app 1 (𝟙 (1 : Index))) = (0 : K)
  exact (congrArg augmentation direction_read).trans rfl

/-- The actual Yoneda ring map at the representable stage kills the local coefficient. -/
example : ((yonedaCommRing.map augmentationMap).app (op Stage)).hom direction = 0 :=
  direction_killed

private theorem zero_killed : (0 : Stage ⟶ R) ≫ augmentationMap.hom = 0 := by
  apply (coyonedaEquiv (F := S) (X := (1 : Index))).injective
  change augmentation (evalSource 0) = (0 : K)
  exact (congrArg augmentation evalSource.map_zero).trans augmentation.map_zero

/-- The original carrier has a nonterminal-stage collision despite global injectivity. -/
example : ¬ Mono augmentationMap.hom := by
  intro h
  let _ : Mono augmentationMap.hom := h
  exact direction_distinct ((cancel_mono augmentationMap.hom).mp
    (direction_killed.trans zero_killed.symm))

private theorem direction_sq : direction * direction = 0 := by
  apply (coyonedaEquiv (F := R) (X := (1 : Index))).injective
  change evalSource (direction * direction) = evalSource 0
  exact (map_mul evalSource direction direction).trans
    ((congrArg₂ (fun (a b : D) ↦ a * b) direction_read direction_read).trans
      ((TrivSqZeroExt.inr_mul_inr K (1 : K) 1).trans evalSource.map_zero.symm))

private def entries (i : Fin 2) : Stage ⟶ R := if i = 1 then direction else 0

private theorem words (w : Fin 3 → Fin 2) : (∏ j, entries (w j)) = 0 := by
  by_cases h : ∀ j, w j = 1
  · have read (j : Fin 3) : entries (w j) = direction := ite_eq_left (h j)
    rw [Fin.prod_univ_three, read, read, read, direction_sq, zero_mul]
  · obtain ⟨j, hj⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)

private def localPoint : Stage ⟶ higherInfinitesimalsTuple R 2 2 := lift R 2 2 entries words

private def zeroPoint : Stage ⟶ higherInfinitesimalsTuple R 2 2 :=
  lift R 2 2 (fun _ ↦ 0) (fun _ ↦ Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 3)) rfl)

private theorem local_coord : localPoint ≫ coord R 2 2 (1 : Fin 2) = direction :=
  (lift_coord R 2 2 entries words 1).trans (ite_eq_left rfl)

private theorem zero_coord_read (i : Fin 2) : zeroPoint ≫ coord R 2 2 i = 0 :=
  lift_coord R 2 2 _ _ i

/-- Read the difference in the actual coordinate at the identity of the local stage. -/
example : ((localPoint ≫ coord R 2 2 (1 : Fin 2)).app 1 (𝟙 (1 : Index))) = ε :=
  (congrArg evalSource local_coord).trans direction_read

private theorem local_image_coord (i : Fin 2) :
    (localPoint ≫ map 2 2 augmentationMap) ≫ coord S 2 2 i = 0 := by
  rw [Category.assoc, map_coord, ← Category.assoc, localPoint, lift_coord]
  by_cases h : i = 1
  · exact (congrArg (· ≫ augmentationMap.hom) (ite_eq_left h : entries i = direction)).trans
      direction_killed
  · exact (congrArg (· ≫ augmentationMap.hom) (ite_eq_right h : entries i = 0)).trans zero_killed

/-- The populated tuple map fails cancellation on the same stage, directly by its coordinates. -/
example : ¬ Mono (map 2 2 augmentationMap) := by
  intro h
  let _ : Mono (map 2 2 augmentationMap) := h
  have same : localPoint ≫ map 2 2 augmentationMap = zeroPoint ≫ map 2 2 augmentationMap := by
    apply higherInfinitesimalsTuple.hom_ext S 2 2
    intro i
    refine (local_image_coord i).trans ?_
    rw [Category.assoc, map_coord, ← Category.assoc, zero_coord_read, zero_killed]
  have eq := (cancel_mono (map 2 2 augmentationMap)).mp same
  exact direction_distinct (local_coord.symm.trans
    ((congrArg (· ≫ coord R 2 2 (1 : Fin 2)) eq).trans (zero_coord_read 1)))

end HigherTupleMapMonoPresheafTests
