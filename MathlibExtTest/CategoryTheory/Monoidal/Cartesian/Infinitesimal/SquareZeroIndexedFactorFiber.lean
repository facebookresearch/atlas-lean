/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroIndexedFactorFiber
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.Algebra.Ring.Pi
import Mathlib.Algebra.Ring.Prod
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic

/-!
At the Boolean stage, the two target factors read the first and second coordinates of
one selected `ZMod 16 × ZMod 16 × ZMod 16` factor. Its third coordinate and the second
source factor can vary within the fiber. With empty target, neither source factor is constrained.
-/

noncomputable section

open CategoryTheory Limits firstOrderInfinitesimals
open scoped RingObj

namespace SquareZeroIndexedFactorFiberTest

attribute [local instance] PointwiseRingTest.typeRingObj

private abbrev A := ZMod 16
private abbrev E := A × A × A
private abbrev P := Bool → E
private abbrev Q (J : Type) := J → A
private abbrev D (V : Type) [Ring V] := firstOrderInfinitesimals V

private def ringProjection (label : Bool) : E →+* A :=
  if label then (RingHom.fst A A).comp (RingHom.snd A (A × A)) else RingHom.fst A (A × A)
private abbrev projection (label : Bool) : E ⟶ A := ↾ringProjection label
private instance (label : Bool) : IsRingHom (projection label) where
  zero_hom := ConcreteCategory.hom_ext _ _ fun _ ↦ (ringProjection label).map_zero
  one_hom := ConcreteCategory.hom_ext _ _ fun _ ↦ (ringProjection label).map_one
  add_hom := ConcreteCategory.hom_ext _ _ fun x ↦ (ringProjection label).map_add x.1 x.2
  mul_hom := ConcreteCategory.hom_ext _ _ fun x ↦ (ringProjection label).map_mul x.1 x.2

private abbrev eval {K V : Type} (label : K) : (K → V) ⟶ V := ↾fun z ↦ z label
private instance {K V : Type} [Ring V] (label : K) : IsRingHom (eval (V := V) label) where
  zero_hom := rfl
  one_hom := rfl
  add_hom := rfl
  mul_hom := rfl

private def carrierLimit (K V : Type) : IsLimit (Fan.mk (K → V) (eval (V := V))) :=
  Fan.IsLimit.mk _ (fun s ↦ ↾fun z k ↦ s.proj k z) (fun _ _ ↦ rfl) (fun _ _ hm ↦ by
    apply ConcreteCategory.hom_ext
    intro z
    funext k
    exact ConcreteCategory.congr_hom (hm k) z)

private abbrev p := eval (K := Bool) (V := E)
private abbrev q (J : Type) := eval (K := J) (V := A)
private abbrev sel (J : Type) : J → Bool := fun _ ↦ false
private abbrev actual {J : Type} (f : J → (E ⟶ A)) [∀ j, IsRingHom (f j)] : D P ⟶ D (Q J) :=
  indexedDiskFactorMorphism (sel J) p (q J) f (carrierLimit J A)

private def diskHom {V : Type} [Ring V] (x : Bool → V) (hx : ∀ b, x b * x b = 0) :
    Bool ⟶ D V := lift (↾x) (ConcreteCategory.hom_ext _ _ hx)
private theorem readDisk {V : Type} [Ring V] (x : Bool → V) (hx : ∀ b, x b * x b = 0) (b : Bool) :
    ι V (diskHom x hx b) = x b :=
  ConcreteCategory.congr_hom (lift_ι (↾x) (ConcreteCategory.hom_ext _ _ hx)) b

private def sourceRaw (choice stage label : Bool) : E :=
  if label then (if choice then 12 else 8, 4, 8)
  else (if stage then 8 else 4, if stage then 4 else 12, if choice then 12 else 4)
private theorem sourceSq (choice stage label : Bool) :
    sourceRaw choice stage label * sourceRaw choice stage label = 0 := by
  cases choice <;> cases stage <;> cases label <;> decide
private def source (choice : Bool) : Bool ⟶ D P :=
  diskHom (sourceRaw choice) (fun stage ↦ funext (sourceSq choice stage))
private theorem sourceRead (choice stage : Bool) :
    ι P (source choice stage) = sourceRaw choice stage :=
  readDisk _ (fun stage ↦ funext (sourceSq choice stage)) stage

private def output (stage label : Bool) : A :=
  if label then if stage then 4 else 12 else if stage then 8 else 4
private theorem outputSq (stage label : Bool) : output stage label * output stage label = 0 := by
  cases stage <;> cases label <;> decide
private def target : Bool ⟶ D (Q Bool) := diskHom output (fun stage ↦ funext (outputSq stage))
private theorem targetRead (stage : Bool) : ι (Q Bool) (target stage) = output stage :=
  readDisk _ (fun stage ↦ funext (outputSq stage)) stage

private theorem carrierRead {J : Type} (f : J → (E ⟶ A)) [∀ j, IsRingHom (f j)]
    (z : D P) (j : J) : (ι (Q J) (actual f z)) j = f j ((ι P z) false) := by
  let r : P ⟶ Q J := factorMorphismCarrierLift (sel J) p (q J) f (carrierLimit J A)
  let := isRingHom_factorMorphismCarrierLift (sel J) p (q J) f (carrierLimit J A)
  have hm : actual f ≫ ι (Q J) = ι P ≫ r := map_ι r
  have hq : r ≫ q J j = p false ≫ f j := Fan.IsLimit.fac (carrierLimit J A) _ j
  exact (congrArg (fun a : D P ⟶ Q J ↦ a z j) hm).trans (ConcreteCategory.congr_hom hq (ι P z))

private theorem sourceInFiber (choice : Bool) : source choice ≫ actual projection = target := by
  apply ConcreteCategory.hom_ext
  intro stage
  apply (mono_iff_injective (ι (Q Bool))).mp inferInstance
  funext label
  change (ι (Q Bool) (actual projection (source choice stage))) label =
    (ι (Q Bool) (target stage)) label
  rw [carrierRead, sourceRead, targetRead]
  cases choice <;> cases stage <;> cases label <;> decide

private abbrev eqv := indexedDiskFactorFiberEquiv (sel Bool) p (q Bool) projection
  (carrierLimit Bool E) (carrierLimit Bool A) target

-- Evaluate the actual forward arrow on a point whose membership was checked by the old map.
private theorem forwardRead (choice stage label : Bool) :
    ι E ((eqv ⟨source choice, sourceInFiber choice⟩ label).val stage) =
      sourceRaw choice stage label := by
  change ι E (map (p label) (source choice stage)) = _
  exact (ConcreteCategory.congr_hom (map_ι (p label)) _).trans
    (congrArg (fun v : P ↦ v label) (sourceRead choice stage))

example : source false ≠ source true := by
  intro h
  have he := congrArg (fun a : Bool ⟶ D P ↦ (ι P (a true) false).2.2) h
  rw [sourceRead, sourceRead] at he
  exact (by decide : (4 : A) ≠ 12) he

example : (ι E ((eqv ⟨source false, sourceInFiber false⟩ false).val true)).2.2 = 4 ∧
    (ι E ((eqv ⟨source true, sourceInFiber true⟩ false).val true)).2.2 = 12 := by
  rw [forwardRead, forwardRead]
  decide

private def factorPoint (choice label : Bool) : Bool ⟶ D E :=
  diskHom (fun stage ↦ sourceRaw choice stage label) (fun stage ↦ sourceSq choice stage label)

private def choices (choice : Bool) (label : Bool) :
    indexedDiskJointFiber (R := fun _ : Bool ↦ E) (sel Bool) (q Bool) projection target label := by
  refine ⟨factorPoint choice label, ?_⟩
  intro j e
  change false = label at e
  subst label
  apply ConcreteCategory.hom_ext
  intro stage
  apply (mono_iff_injective (ι A)).mp inferInstance
  change ι A (map (projection j) (factorPoint choice false stage)) =
    ι A (map (q Bool j) (target stage))
  rw [show ι A (map (projection j) (factorPoint choice false stage)) =
    projection j (ι E (factorPoint choice false stage)) from
      ConcreteCategory.congr_hom (map_ι (projection j)) _,
    show ι A (map (q Bool j) (target stage)) = (ι (Q Bool) (target stage)) j from
      ConcreteCategory.congr_hom (map_ι (q Bool j)) _,
    show ι E (factorPoint choice false stage) = sourceRaw choice stage false from
      readDisk _ (fun stage ↦ sourceSq choice stage false) stage, targetRead]
  cases choice <;> cases stage <;> cases j <;> decide

-- Read an assembled point via the original disk lift and supplied carrier fan projection.
private theorem assembledRead (x : Bool → (Bool ⟶ D E)) (stage label : Bool) :
    (ι P (assembleDiskPoint p (carrierLimit Bool E) x stage)) label = ι E (x label stage) := by
  have h : assembleDiskPoint p (carrierLimit Bool E) x ≫ ι P ≫ p label = x label ≫ ι E := by
    unfold assembleDiskPoint
    rw [lift_ι_assoc]
    exact Fan.IsLimit.fac (carrierLimit Bool E) _ label
  exact ConcreteCategory.congr_hom h stage

private theorem inverseRead (choice stage label : Bool) :
    (ι P ((eqv.symm (choices choice)).val stage)) label = sourceRaw choice stage label :=
  (assembledRead (factorPoint choice) stage label).trans
    (readDisk _ (fun stage ↦ sourceSq choice stage label) stage)

example : ((ι P ((eqv.symm (choices false)).val true)) false).2.2 = 4 ∧
    ((ι P ((eqv.symm (choices true)).val true)) false).2.2 = 12 := by
  rw [inverseRead, inverseRead]
  decide

private abbrev emptyMaps (j : Empty) : E ⟶ A := j.elim
private instance (j : Empty) : IsRingHom (emptyMaps j) := j.elim
private def emptyTarget : Bool ⟶ D (Q Empty) := diskHom (fun _ j ↦ j.elim)
  (fun _ ↦ funext fun j ↦ j.elim)
private abbrev emptyEquiv := indexedDiskFactorFiberEquiv (sel Empty) p (q Empty) emptyMaps
  (carrierLimit Bool E) (carrierLimit Empty A) emptyTarget
private def emptyChoices (choice label : Bool) :
    indexedDiskJointFiber (R := fun _ : Bool ↦ E) (sel Empty) (q Empty)
      emptyMaps emptyTarget label :=
  ⟨factorPoint choice label, fun j ↦ j.elim⟩

private theorem emptyRead (choice : Bool) :
    ((ι P ((emptyEquiv.symm (emptyChoices choice)).val false)) true).1 =
      (sourceRaw choice false true).1 :=
  congrArg Prod.fst ((assembledRead (factorPoint choice) false true).trans
    (readDisk _ (fun stage ↦ sourceSq choice stage true) false))

example : ((ι P ((emptyEquiv.symm (emptyChoices false)).val false)) true).1 = 8 ∧
    ((ι P ((emptyEquiv.symm (emptyChoices true)).val false)) true).1 = 12 := by
  rw [emptyRead, emptyRead]
  decide

private theorem sourceInEmptyFiber (choice : Bool) :
    source choice ≫ actual emptyMaps = emptyTarget := by
  apply ConcreteCategory.hom_ext
  intro stage
  apply (mono_iff_injective (ι (Q Empty))).mp inferInstance
  funext label
  exact label.elim

private abbrev omitAtEmpty := indexedDiskJointFiberOmitted (R := fun _ : Bool ↦ E)
  (sel Empty) (q Empty) emptyMaps emptyTarget true (fun label ↦ label.elim)

private theorem emptyForward (choice : Bool) :
    (ι E (omitAtEmpty (emptyEquiv ⟨source choice, sourceInEmptyFiber choice⟩ true) false)).1 =
      (sourceRaw choice false true).1 := by
  change (ι E (map (p true) (source choice false))).1 = _
  exact congrArg Prod.fst ((ConcreteCategory.congr_hom (map_ι (p true)) _).trans
    (congrArg (fun v : P ↦ v true) (sourceRead choice false)))

example :
    (ι E (omitAtEmpty (emptyEquiv ⟨source false, sourceInEmptyFiber false⟩ true) false)).1 = 8 ∧
    (ι E (omitAtEmpty (emptyEquiv ⟨source true, sourceInEmptyFiber true⟩ true) false)).1 = 12 := by
  rw [emptyForward, emptyForward]
  decide

end SquareZeroIndexedFactorFiberTest
