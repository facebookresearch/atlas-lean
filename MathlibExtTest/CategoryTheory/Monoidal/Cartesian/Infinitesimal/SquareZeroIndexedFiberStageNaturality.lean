/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroIndexedFiberStageNaturality
import all MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroIndexedFactorFiber
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.Algebra.Ring.Pi
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic

/-!
Boolean negation exchanges two stages of a nonconstant disk point. The selected coordinate
changes from `4` to `8` on restriction at `false`. Two choices over that same target have
restricted omitted coordinates `12` and `4`. The empty target leaves these choices intact.
-/

noncomputable section

open CategoryTheory Limits firstOrderInfinitesimals
open scoped RingObj

namespace SquareZeroIndexedFiberStageNaturalityTest

attribute [local instance] PointwiseRingTest.typeRingObj

private abbrev A := ZMod 16
private abbrev P := Bool → A
private abbrev Q (J : Type) := J → A
private abbrev D (V : Type) [Ring V] := firstOrderInfinitesimals V
private abbrev R : Bool → Type := fun _ ↦ A
private abbrev flip : Bool ⟶ Bool := ↾Bool.not
private abbrev eval {K : Type} (label : K) : (K → A) ⟶ A := ↾fun z ↦ z label
private instance {K : Type} (label : K) : IsRingHom (eval label) where
  zero_hom := rfl
  one_hom := rfl
  add_hom := rfl
  mul_hom := rfl

private def carrierLimit (K : Type) : IsLimit (Fan.mk (K → A) eval) :=
  Fan.IsLimit.mk _ (fun s ↦ ↾fun x k ↦ s.proj k x) (fun _ _ ↦ rfl) (fun _ _ h ↦ by
    apply ConcreteCategory.hom_ext
    intro x
    funext k
    exact ConcreteCategory.congr_hom (h k) x)

private abbrev sel (J : Type) : J → Bool := fun _ ↦ false
private abbrev factor {J : Type} (_ : J) : A ⟶ A := 𝟙 A
private instance {J : Type} (j : J) : IsRingHom (factor j) := inferInstance
private abbrev actual (J : Type) : D P ⟶ D (Q J) :=
  indexedDiskFactorMorphism (R := R) (sel J) eval eval factor (carrierLimit J)

private def diskHom {V : Type} [Ring V] (x : Bool → V) (hx : ∀ b, x b * x b = 0) :
    Bool ⟶ D V := lift (↾x) (ConcreteCategory.hom_ext _ _ hx)
private theorem readDisk {V : Type} [Ring V] (x : Bool → V) (hx : ∀ b, x b * x b = 0) (b : Bool) :
    ι V (diskHom x hx b) = x b :=
  ConcreteCategory.congr_hom (lift_ι (↾x) (ConcreteCategory.hom_ext _ _ hx)) b

private def raw (choice stage label : Bool) : A :=
  if label then (if stage then (if choice then 4 else 12) else (if choice then 12 else 8))
  else (if stage then 8 else 4)
private theorem raw_sq (choice stage label : Bool) :
    raw choice stage label * raw choice stage label = 0 := by
  cases choice <;> cases stage <;> cases label <;> decide
private def source (choice : Bool) : Bool ⟶ D P :=
  diskHom (raw choice) (fun stage ↦ funext (raw_sq choice stage))
private theorem sourceRead (choice stage : Bool) : ι P (source choice stage) = raw choice stage :=
  readDisk _ (fun stage ↦ funext (raw_sq choice stage)) stage

private def target (J : Type) : Bool ⟶ D (Q J) :=
  diskHom (fun stage _ ↦ raw false stage false)
    (fun stage ↦ funext fun _ ↦ raw_sq false stage false)
private theorem targetRead (J : Type) (stage : Bool) :
    ι (Q J) (target J stage) = fun _ ↦ raw false stage false :=
  readDisk _ (fun stage ↦ funext fun _ ↦ raw_sq false stage false) stage

private theorem sourceInFiber (J : Type) (choice : Bool) : source choice ≫ actual J = target J := by
  let r : P ⟶ Q J := factorMorphismCarrierLift (R := R) (sel J) eval eval factor (carrierLimit J)
  let := isRingHom_factorMorphismCarrierLift (R := R) (sel J) eval eval factor (carrierLimit J)
  have hm : actual J ≫ ι (Q J) = ι P ≫ r := map_ι r
  apply ConcreteCategory.hom_ext
  intro stage
  apply (mono_iff_injective (ι (Q J))).mp inferInstance
  funext label
  have hproj : r ≫ eval label = eval false ≫ factor label :=
    Fan.IsLimit.fac (carrierLimit J) _ label
  change (ι (Q J) (actual J (source choice stage))) label = (ι (Q J) (target J stage)) label
  refine (congrArg (fun k : D P ⟶ Q J ↦ k (source choice stage) label) hm).trans ?_
  refine (ConcreteCategory.congr_hom hproj (ι P (source choice stage))).trans ?_
  change (ι P (source choice stage)) false = (ι (Q J) (target J stage)) label
  rw [sourceRead, targetRead]
  rfl

private abbrev carrierRestrict (J : Type) :=
  indexedDiskPostFiberPrecomp (R := R) (sel J) eval eval factor (carrierLimit J) flip (target J)
private abbrev jointRestrict (J : Type) :=
  indexedDiskJointFiberPrecomp (R := R) (sel J) eval factor flip (target J)
private abbrev eqv (J : Type) (y : Bool ⟶ D (Q J)) :=
  indexedDiskFactorFiberEquiv (R := R) (sel J) eval eval factor
    (carrierLimit Bool) (carrierLimit J) y
private abbrev original (J : Type) (choice : Bool) :
    {x : Bool ⟶ D P // x ≫ actual J = target J} := ⟨source choice, sourceInFiber J choice⟩

private theorem forwardAfter (J : Type) (choice stage label : Bool) :
    ι A ((eqv J (flip ≫ target J) (carrierRestrict J (original J choice)) label).val stage) =
      raw choice (!stage) label := by
  change ι A (map (eval label) (source choice (!stage))) = _
  exact (ConcreteCategory.congr_hom (map_ι (eval label)) _).trans
    (congrArg (fun v : P ↦ v label) (sourceRead choice (!stage)))

private theorem forwardBefore (J : Type) (choice stage label : Bool) :
    ι A ((jointRestrict J label (eqv J (target J) (original J choice) label)).val stage) =
      raw choice (!stage) label := by
  change ι A (map (eval label) (source choice (!stage))) = _
  exact (ConcreteCategory.congr_hom (map_ι (eval label)) _).trans
    (congrArg (fun v : P ↦ v label) (sourceRead choice (!stage)))

private def factorPoint (choice label : Bool) : Bool ⟶ D A :=
  diskHom (fun stage ↦ raw choice stage label) (fun stage ↦ raw_sq choice stage label)
private theorem factorRead (choice stage label : Bool) :
    ι A (factorPoint choice label stage) = raw choice stage label :=
  readDisk _ (fun stage ↦ raw_sq choice stage label) stage

private def choices (J : Type) (choice label : Bool) :
    indexedDiskJointFiber (R := R) (sel J) eval factor (target J) label := by
  refine ⟨factorPoint choice label, ?_⟩
  intro j e
  change false = label at e
  subst label
  apply ConcreteCategory.hom_ext
  intro stage
  apply (mono_iff_injective (ι A)).mp inferInstance
  change ι A (map (factor j) (factorPoint choice false stage)) =
    ι A (map (eval j) (target J stage))
  have h₁ : ι A (map (factor j) (factorPoint choice false stage)) =
      ι A (factorPoint choice false stage) := ConcreteCategory.congr_hom (map_ι (factor j)) _
  have h₂ : ι A (map (eval j) (target J stage)) = (ι (Q J) (target J stage)) j :=
    ConcreteCategory.congr_hom (map_ι (eval j)) _
  rw [h₁, h₂, factorRead, targetRead]
  rfl

-- Read the inverse by unfolding the original square-zero lift and its native carrier fan.
private theorem assembledRead (x : Bool → (Bool ⟶ D A)) (stage label : Bool) :
    ι P (assembleDiskPoint eval (carrierLimit Bool) x stage) label = ι A (x label stage) := by
  have h : assembleDiskPoint eval (carrierLimit Bool) x ≫ ι P ≫ eval label = x label ≫ ι A := by
    unfold assembleDiskPoint
    rw [lift_ι_assoc]
    exact Fan.IsLimit.fac (carrierLimit Bool) _ label
  exact ConcreteCategory.congr_hom h stage

private theorem inverseAfter (J : Type) (choice stage label : Bool) :
    ι P (((eqv J (flip ≫ target J)).symm
      (fun i ↦ jointRestrict J i (choices J choice i))).val stage) label =
        raw choice (!stage) label :=
  (assembledRead (fun i ↦ flip ≫ factorPoint choice i) stage label).trans
    (factorRead choice (!stage) label)

private theorem inverseBefore (J : Type) (choice stage label : Bool) :
    ι P ((carrierRestrict J ((eqv J (target J)).symm (choices J choice))).val stage) label =
      raw choice (!stage) label :=
  (assembledRead (factorPoint choice) (!stage) label).trans (factorRead choice (!stage) label)

private abbrev one := PUnit.{1}

example : ι (Q one) ((flip ≫ target one) false) PUnit.unit = 8 ∧
    ι (Q one) ((flip ≫ target one) true) PUnit.unit = 4 := by
  change ι (Q one) (target one true) PUnit.unit = 8 ∧
    ι (Q one) (target one false) PUnit.unit = 4
  rw [targetRead, targetRead]
  decide

example : source false ≠ source true := by
  intro h
  have he := congrArg (fun x : Bool ⟶ D P ↦ ι P (x true) true) h
  change ι P (source false true) true = ι P (source true true) true at he
  rw [sourceRead, sourceRead] at he
  exact (by decide : (12 : A) ≠ 4) he

private def observeForwardAfter (J : Type) (choice : Bool) : A :=
  ι A ((eqv J (flip ≫ target J) (carrierRestrict J (original J choice)) true).val false)
private def observeForwardBefore (J : Type) (choice : Bool) : A :=
  ι A ((jointRestrict J true (eqv J (target J) (original J choice) true)).val false)
private def observeInverseAfter (J : Type) (choice : Bool) : A :=
  ι P (((eqv J (flip ≫ target J)).symm
    (fun i ↦ jointRestrict J i (choices J choice i))).val false) true
private def observeInverseBefore (J : Type) (choice : Bool) : A :=
  ι P ((carrierRestrict J ((eqv J (target J)).symm (choices J choice))).val false) true

example : (observeForwardAfter one false, observeForwardAfter one true) = (12, 4) :=
  Prod.ext (forwardAfter one false false true) (forwardAfter one true false true)

example : (observeForwardBefore one false, observeForwardBefore one true) = (12, 4) :=
  Prod.ext (forwardBefore one false false true) (forwardBefore one true false true)

example : (observeInverseAfter one false, observeInverseAfter one true) = (12, 4) :=
  Prod.ext (inverseAfter one false false true) (inverseAfter one true false true)

example : (observeInverseBefore one false, observeInverseBefore one true) = (12, 4) :=
  Prod.ext (inverseBefore one false false true) (inverseBefore one true false true)

example : (observeForwardAfter Empty false, observeForwardAfter Empty true) = (12, 4) :=
  Prod.ext (forwardAfter Empty false false true) (forwardAfter Empty true false true)

example : (observeForwardBefore Empty false, observeForwardBefore Empty true) = (12, 4) :=
  Prod.ext (forwardBefore Empty false false true) (forwardBefore Empty true false true)

example : (observeInverseAfter Empty false, observeInverseAfter Empty true) = (12, 4) :=
  Prod.ext (inverseAfter Empty false false true) (inverseAfter Empty true false true)

example : (observeInverseBefore Empty false, observeInverseBefore Empty true) = (12, 4) :=
  Prod.ext (inverseBefore Empty false false true) (inverseBefore Empty true false true)

end SquareZeroIndexedFiberStageNaturalityTest
