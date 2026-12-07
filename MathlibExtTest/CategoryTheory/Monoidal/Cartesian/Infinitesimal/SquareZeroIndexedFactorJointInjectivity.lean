/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroIndexedFactorJointInjectivity
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.Algebra.Ring.Pi
import Mathlib.Algebra.Ring.Prod
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic

/-!
On the square-zero disk of `ZMod 16 × ZMod 16`, the two ring projections separate points
jointly, although neither separates them alone. Selecting both projections at both source
labels retains both coordinates; skipping one label loses its nonzero disk coordinate.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory firstOrderInfinitesimals
open scoped AddMonObj RingObj

namespace SquareZeroIndexedFactorJointInjectivityTest

attribute [local instance] PointwiseRingTest.typeRingObj

private abbrev A := ZMod 16
private abbrev E := A × A
private abbrev P := Bool → E
private abbrev Q (J : Type) := J → A
private abbrev D (A : Type) [Ring A] := firstOrderInfinitesimals A
private abbrev T := 𝟙_ Type

private def coordinateRing (side : Bool) : E →+* A :=
  if side then RingHom.snd A A else RingHom.fst A A

private abbrev project (side : Bool) : E ⟶ A := ↾coordinateRing side
private instance (side : Bool) : IsRingHom (project side) where
  zero_hom := ConcreteCategory.hom_ext _ _ fun _ ↦ (coordinateRing side).map_zero
  one_hom := ConcreteCategory.hom_ext _ _ fun _ ↦ (coordinateRing side).map_one
  add_hom := ConcreteCategory.hom_ext _ _ fun x ↦ (coordinateRing side).map_add x.1 x.2
  mul_hom := ConcreteCategory.hom_ext _ _ fun x ↦ (coordinateRing side).map_mul x.1 x.2

private abbrev eval {K V : Type} (label : K) : (K → V) ⟶ V := ↾fun z ↦ z label

private instance {K V : Type} [Ring V] (label : K) : IsRingHom (eval (V := V) label) where
  zero_hom := rfl
  one_hom := rfl
  add_hom := rfl
  mul_hom := rfl

private def carrierLimit (K V : Type) :
    IsLimit (Fan.mk (K → V) (eval (V := V))) :=
  Fan.IsLimit.mk _ (fun s ↦ ↾fun z k ↦ s.proj k z) (fun _ _ ↦ rfl) (fun _ _ hm ↦ by
    apply ConcreteCategory.hom_ext
    intro z
    funext k
    exact ConcreteCategory.congr_hom (hm k) z)

private abbrev p := eval (K := Bool) (V := E)
private abbrev q (J : Type) := eval (K := J) (V := A)
private abbrev comparisonP := indexedProductDiskIso p (carrierLimit Bool E)
private abbrev comparisonQ (J : Type) := indexedProductDiskIso (q J) (carrierLimit J A)

private abbrev actual {J : Type} (sel : J → Bool) (side : J → Bool) : D P ⟶ D (Q J) :=
  indexedDiskFactorMorphism sel p (q J) (fun j ↦ project (side j)) (carrierLimit J A)

private abbrev selected {J : Type} (sel : J → Bool) (side : J → Bool) :
    (∏ᶜ fun _ : Bool ↦ D E) ⟶ (∏ᶜ fun _ : J ↦ D A) :=
  Pi.map' sel (fun j ↦ map (project (side j)))

private def disk {V : Type} [Ring V] (value : V) (hs : value * value = 0) : D V :=
  lift (T := T) (↾fun _ ↦ value) (ConcreteCategory.hom_ext _ _ (fun _ ↦ hs)) PUnit.unit

private theorem readDisk {V : Type} [Ring V] (value : V) (hs : value * value = 0) :
    ι V (disk value hs) = value := by
  let g : T ⟶ V := ↾fun _ ↦ value
  have hg : g * g = 0 := ConcreteCategory.hom_ext _ _ (fun _ ↦ hs)
  exact ConcreteCategory.congr_hom (lift_ι g hg) PUnit.unit

private theorem readFactor (side : Bool) (x : D E) :
    ι A (map (project side) x) = coordinateRing side (ι E x) :=
  ConcreteCategory.congr_hom (map_ι (project side)) x

private def changedPair (side : Bool) : E := if side then (4, 0) else (0, 12)
private theorem changedPair_sq (side : Bool) : changedPair side * changedPair side = 0 := by
  cases side <;> decide
private def changedDisk (side : Bool) : D E := disk (changedPair side) (changedPair_sq side)

example (side : Bool) : ¬ Function.Injective (map (project side)) := by
  intro hinj
  let zeroDisk := disk (0 : E) (by simp)
  have hz : ι E zeroDisk = 0 := readDisk 0 (by simp)
  have hc : ι E (changedDisk side) = changedPair side :=
    readDisk (changedPair side) (changedPair_sq side)
  have he : map (project side) (changedDisk side) = map (project side) zeroDisk := by
    apply (mono_iff_injective (ι A)).mp inferInstance
    rw [readFactor, readFactor, hc, hz]
    cases side <;> decide
  have hbad : changedPair side = 0 := hc.symm.trans ((congrArg (ι E) (hinj he)).trans hz)
  cases side <;> exact (by decide : changedPair _ ≠ 0) hbad

private theorem carrier_read {J : Type} (sel : J → Bool) (side : J → Bool) (x : D P) (j : J) :
    (ι (Q J) (actual sel side x)) j = coordinateRing (side j) ((ι P x) (sel j)) := by
  let r : P ⟶ Q J := factorMorphismCarrierLift sel p (q J) (fun j ↦ project (side j))
    (carrierLimit J A)
  let := isRingHom_factorMorphismCarrierLift sel p (q J) (fun j ↦ project (side j))
    (carrierLimit J A)
  have hm : actual sel side ≫ ι (Q J) = ι P ≫ r := map_ι r
  have hj : r ≫ q J j = p (sel j) ≫ project (side j) := Fan.IsLimit.fac (carrierLimit J A) _ j
  exact (congrArg (fun a : D P ⟶ Q J ↦ a x j) hm).trans (ConcreteCategory.congr_hom hj (ι P x))

private theorem pi_read {J : Type} (sel : J → Bool) (side : J → Bool) (x : D P) (j : J) :
    ι A (Pi.π (fun _ : J ↦ D A) j (selected sel side (comparisonP.hom x))) =
      coordinateRing (side j) ((ι P x) (sel j)) := by
  have h : selected sel side ≫ Pi.π (fun _ : J ↦ D A) j =
      Pi.π (fun _ : Bool ↦ D E) (sel j) ≫ map (project (side j)) := Pi.map'_comp_π _ _ _
  have hs : (comparisonP.hom ≫ Pi.π (fun _ : Bool ↦ D E) (sel j)) ≫ ι E =
      ι P ≫ p (sel j) :=
    (congrArg (· ≫ ι E) (indexedProductDiskIso_hom_π p (carrierLimit Bool E) (sel j))).trans
      (map_ι (p (sel j)))
  exact (congrArg (fun a ↦ ι A (a (comparisonP.hom x))) h).trans
    ((readFactor (side j) _).trans (congrArg (coordinateRing (side j))
      (ConcreteCategory.congr_hom hs x)))

private def raw (vary : Bool) (label : Bool) : E :=
  if label then if vary then (12, 8) else (8, 4) else (4, 12)
private theorem raw_sq (vary : Bool) : raw vary * raw vary = 0 := by
  funext label
  cases vary <;> cases label <;> decide
private def source (vary : Bool) : D P := disk (raw vary) (raw_sq vary)
private theorem source_read (vary : Bool) : ι P (source vary) = raw vary :=
  readDisk (raw vary) (raw_sq vary)

private abbrev bothSel : Bool × Bool → Bool := Prod.fst
private abbrev bothSide : Bool × Bool → Bool := Prod.snd

private def viaCarrier (j : Bool × Bool) : A :=
  ι A (Pi.π (fun _ : Bool × Bool ↦ D A) j
    ((comparisonQ (Bool × Bool)).hom (actual bothSel bothSide (source false))))

private theorem viaCarrier_read (j : Bool × Bool) :
    viaCarrier j = coordinateRing (bothSide j) (raw false (bothSel j)) := by
  let family (j : Bool × Bool) := D A
  have he : ((comparisonQ (Bool × Bool)).hom ≫ Pi.π family j) ≫ ι A =
      ι (Q (Bool × Bool)) ≫ q (Bool × Bool) j :=
    (congrArg (· ≫ ι A) (indexedProductDiskIso_hom_π (q (Bool × Bool))
      (carrierLimit (Bool × Bool) A) j)).trans (map_ι (q (Bool × Bool) j))
  exact (ConcreteCategory.congr_hom he (actual bothSel bothSide (source false))).trans
    ((carrier_read bothSel bothSide (source false) j).trans
      (congrArg (fun v : P ↦ coordinateRing (bothSide j) (v (bothSel j))) (source_read false)))

example : viaCarrier (false, false) = 4 ∧ viaCarrier (false, true) = 12 ∧
    viaCarrier (true, false) = 8 ∧ viaCarrier (true, true) = 4 := by
  simp only [viaCarrier_read]
  decide

private def viaPi (j : Bool × Bool) : A :=
  ι A (Pi.π (fun _ : Bool × Bool ↦ D A) j
    (selected bothSel bothSide (comparisonP.hom (source false))))

example : viaPi (false, false) = 4 ∧ viaPi (false, true) = 12 ∧
    viaPi (true, false) = 8 ∧ viaPi (true, true) = 4 := by
  simp only [viaPi, pi_read, source_read]
  decide

example : Function.Injective (actual bothSel bothSide) := by
  apply (injective_indexedDiskFactorMorphism_iff bothSel p (q (Bool × Bool))
    (fun j ↦ project (bothSide j)) (carrierLimit Bool E) (carrierLimit (Bool × Bool) A)).mpr
  intro label x y h
  apply (mono_iff_injective (ι E)).mp inferInstance
  apply Prod.ext
  · exact (readFactor false x).symm.trans
      ((congrArg (ι A) (h (label, false) rfl)).trans (readFactor false y))
  · exact (readFactor true x).symm.trans
      ((congrArg (ι A) (h (label, true) rfl)).trans (readFactor true y))

private abbrev omitTrue : Bool → Bool := fun _ ↦ false

example : source false ≠ source true ∧
    actual omitTrue id (source false) = actual omitTrue id (source true) := by
  constructor
  · intro h
    have hc := congrArg (fun z : D P ↦ ((ι P z) true).1) h
    change ((ι P (source false)) true).1 = ((ι P (source true)) true).1 at hc
    rw [source_read, source_read] at hc
    exact (by decide : (8 : A) ≠ 12) hc
  · apply (mono_iff_injective (ι (Q Bool))).mp inferInstance
    funext label
    rw [carrier_read, carrier_read, source_read, source_read]
    rfl

end SquareZeroIndexedFactorJointInjectivityTest
