/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroWideWholeTargetSections
import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroWidePullbackFactorSections
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.Algebra.Ring.Pi
import Mathlib.Algebra.Ring.Prod
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic

/-!
# Cross-factor dependence at a nonzero base

The source has two tail coordinates at each label and the target retains the first.
A section fills the second tail coordinate from the other label. It is not an
assembly of separate factor sections, even though the original map has such sections.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory firstOrderInfinitesimals
open scoped RingObj

namespace SquareZeroWidePullbackWholeTargetSectionsTest

attribute [local instance] PointwiseRingTest.typeRingObj

private abbrev A := ZMod 4
private abbrev D (U : Type) [Ring U] := firstOrderInfinitesimals U
private abbrev Total (X : Type) := A × (Bool → X)
private abbrev Leg (X : Type) := A × X
private abbrev Src := Total (A × A)
private abbrev Dst := Total A

private def internal {X Y : Type} [Ring X] [Ring Y] (hom : X →+* Y) :
    RingObjCat.mk X ⟶ RingObjCat.mk Y where
  hom := ↾hom
  isRingHom :=
    { zero_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ hom.map_zero)
      one_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ hom.map_one)
      add_hom := ConcreteCategory.hom_ext _ _ (fun x ↦ hom.map_add x.1 x.2)
      mul_hom := ConcreteCategory.hom_ext _ _ (fun x ↦ hom.map_mul x.1 x.2) }

private abbrev base (X : Type) [Ring X] :=
  internal (X := Total X) (Y := A) (RingHom.fst A (Bool → X))
private abbrev factorBase (X : Type) [Ring X] (_ : Bool) :=
  internal (X := Leg X) (Y := A) (RingHom.fst A X)
private abbrev factor (X : Type) [Ring X] (i : Bool) := internal (X := Total X) (Y := Leg X)
  ((RingHom.fst A (Bool → X)).prod
    ((Pi.evalRingHom (fun _ : Bool ↦ X) i).comp (RingHom.snd A (Bool → X))))
private theorem compatible (X : Type) [Ring X] (i : Bool) :
    (factor X i).hom ≫ (factorBase X i).hom = (base X).hom := rfl

private def carrierLimit (X : Type) [Ring X] :
    IsLimit (WidePullbackCone.mk (base X).hom (fun i ↦ (factor X i).hom) (compatible X)) := by
  refine WidePullbackCone.IsLimit.mk _ (fun s ↦ ↾fun x ↦ (s.base x, fun i ↦ (s.π i x).2))
    (fun _ ↦ rfl) ?_ ?_
  · intro s i
    apply ConcreteCategory.hom_ext
    intro x
    exact Prod.ext (congrArg (fun a : s.pt ⟶ A ↦ a x) (s.condition i)).symm rfl
  · intro s h hb hp
    apply ConcreteCategory.hom_ext
    intro x
    exact Prod.ext (congrArg (fun a : s.pt ⟶ A ↦ a x) hb)
      (funext fun i ↦ congrArg (fun a : s.pt ⟶ Leg X ↦ (a x).2) (hp i))

private def forgetSecond : Src →+* Dst where
  toFun x := (x.1, fun i ↦ (x.2 i).1)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private def cross : Dst →+* Src where
  toFun x := (x.1, fun i ↦ (x.2 i, x.2 (!i)))
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private abbrev m := internal forgetSecond
private abbrev k (_ : Bool) := internal (RingHom.prodMap (RingHom.id A) (RingHom.fst A A))
private theorem mapBase : m ≫ base A = base (A × A) := RingObjCat.hom_ext rfl
private theorem mapFactorBase (i : Bool) : k i ≫ factorBase A i = factorBase (A × A) i :=
  RingObjCat.hom_ext rfl
private theorem mapFactors (i : Bool) : m ≫ factor A i = factor (A × A) i ≫ k i :=
  RingObjCat.hom_ext rfl

private abbrev crossSection := map (internal cross).hom
private theorem rightInverse : crossSection ≫ map m.hom = 𝟙 (D Dst) := by
  apply firstOrderInfinitesimals.hom_ext
  rw [Category.assoc, map_ι, map_ι_assoc, Category.id_comp]
  rfl
private theorem overBase : crossSection ≫ map (base (A × A)).hom = map (base A).hom := by
  apply firstOrderInfinitesimals.hom_ext
  rw [Category.assoc, map_ι, map_ι_assoc, map_ι]
  rfl

private def target (other : A) : Dst := (2, fun i ↦ if i then other else 2)
private theorem targetSq (other : A) (h : other * other = 0) :
    target other * target other = 0 := by
  refine Prod.ext (by decide : (2 : A) * 2 = 0) (funext fun i ↦ ?_)
  cases i
  · exact (by decide : (2 : A) * 2 = 0)
  · exact h
private def point (other : A) (h : other * other = 0) : PUnit ⟶ D Dst :=
  lift (↾fun _ ↦ target other) (ConcreteCategory.hom_ext _ _ fun _ ↦ targetSq other h)
@[reassoc]
private theorem pointCoord (other : A) (h : other * other = 0) :
    point other h ≫ ι Dst = ↾fun _ ↦ target other := by unfold point; exact lift_ι _ _
private abbrev first := point 0 (by decide)
private abbrev second := point 2 (by decide)

private theorem sameFalse : first ≫ map (factor A false).hom =
    second ≫ map (factor A false).hom := by
  apply firstOrderInfinitesimals.hom_ext
  rw [Category.assoc, Category.assoc, map_ι, pointCoord_assoc, pointCoord_assoc]
  rfl

/-- Both points have base two and the same first leg, but their other legs differ. -/
example : (first ≫ ι Dst ≫ (base A).hom) PUnit.unit = 2 ∧
    (second ≫ ι Dst ≫ (base A).hom) PUnit.unit = 2 ∧
    first ≫ map (factor A false).hom = second ≫ map (factor A false).hom ∧
    (first ≫ ι Dst ≫ (factor A true).hom) PUnit.unit = (2, 0) ∧
    (second ≫ ι Dst ≫ (factor A true).hom) PUnit.unit = (2, 2) := by
  simp only [pointCoord_assoc]
  exact ⟨rfl, rfl, sameFalse, rfl, rfl⟩

private theorem crossRead (other : A) (h : other * other = 0) :
    (point other h ≫ crossSection ≫ ι Src ≫ (factor (A × A) false).hom) PUnit.unit =
      (2, (2, other)) := by
  rw [map_ι_assoc, pointCoord_assoc]
  rfl

private theorem compositeRead (other : A) (h : other * other = 0) :
    (point other h ≫ crossSection ≫ map m.hom ≫ ι Dst) PUnit.unit = target other := by
  rw [map_ι, map_ι_assoc, pointCoord_assoc]
  rfl

/-- The literal section lands at unequal source legs and the two composites recover
both independently supplied target tuples. -/
example : (first ≫ crossSection ≫ ι Src ≫ (factor (A × A) false).hom) PUnit.unit = (2, (2, 0)) ∧
    (second ≫ crossSection ≫ ι Src ≫ (factor (A × A) false).hom) PUnit.unit = (2, (2, 2)) ∧
    (first ≫ crossSection ≫ map m.hom ≫ ι Dst) PUnit.unit = target 0 ∧
    (second ≫ crossSection ≫ map m.hom ≫ ι Dst) PUnit.unit = target 2 :=
  ⟨crossRead 0 _, crossRead 2 _, compositeRead 0 _, compositeRead 2 _⟩

private abbrev FactorSections := ∀ i, {s : D (Leg A) ⟶ D (Leg (A × A)) //
  s ≫ map (k i).hom = 𝟙 _ ∧ s ≫ map (factorBase (A × A) i).hom = map (factorBase A i).hom}
private abbrev assemble (sections : FactorSections) := diskWidePullbackSectionOfFactors
  (compatible (A × A)) (compatible A) (carrierLimit (A × A)) (carrierLimit A)
  k mapFactorBase m mapBase mapFactors sections

private theorem assembledFalse (sections : FactorSections) :
    (assemble sections).val ≫ ι Src ≫ (factor (A × A) false).hom =
      map (factor A false).hom ≫ (sections false).val ≫ ι (Leg (A × A)) := by
  let srcIso := diskWidePullbackIso (compatible (A × A)) (carrierLimit (A × A))
  let dstIso := diskWidePullbackIso (compatible A) (carrierLimit A)
  let arrows := fun i ↦ map (factorBase A i).hom
  let components i := (𝟙 _ ≫ dstIso.hom ≫ WidePullback.π arrows i) ≫ (sections i).val
  let native := WidePullback.lift (arrows := fun i ↦ map (factorBase (A × A) i).hom)
    (map (base A).hom) components (by
      intro i
      simp only [components, Category.assoc, (sections i).property.2, WidePullback.π_arrow,
        diskWidePullbackIso_hom_base, Category.id_comp, dstIso, arrows])
  change (native ≫ srcIso.inv) ≫ ι Src ≫ (factor (A × A) false).hom = _
  rw [Category.assoc, diskWidePullbackIso_inv_π, WidePullback.lift_π_assoc]
  dsimp only [components, dstIso]
  rw [Category.id_comp, diskWidePullbackIso_hom_π, Category.assoc]

/-- Every factorwise assembly reads the same value on the two equal first legs, so
none is the cross-factor section. -/
example (sections : FactorSections) : (assemble sections).val ≠ crossSection := by
  intro equality
  have factored := assembledFalse sections
  rw [equality] at factored
  have e := congrArg (fun a ↦ (a ≫ (sections false).val ≫ ι (Leg (A × A))) PUnit.unit) sameFalse
  simp only [Category.assoc, ← factored] at e
  rw [crossRead 0 (by decide), crossRead 2 (by decide)] at e
  exact (by decide : (0 : A) ≠ 2) (congrArg (fun x : Leg (A × A) ↦ x.2.2) e)

example : (diskWidePullbackSectionEquivLifts (compatible (A × A)) (compatible A)
    (carrierLimit (A × A)) (carrierLimit A) k mapFactorBase m mapBase mapFactors).symm
      ((diskWidePullbackSectionEquivLifts (compatible (A × A)) (compatible A)
        (carrierLimit (A × A)) (carrierLimit A) k mapFactorBase m mapBase mapFactors)
          ⟨crossSection, rightInverse, overBase⟩) = ⟨crossSection, rightInverse, overBase⟩ :=
  Equiv.symm_apply_apply _ _

end SquareZeroWidePullbackWholeTargetSectionsTest
