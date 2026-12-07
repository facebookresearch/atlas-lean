/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroIndexedProductFactorMorphismImage
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.DualNumber

/-!
Both target factors read the same integer dual-number coordinate, modulo four and six
respectively. The coefficients `(3, 5)` have the common lift `11`; `(2, 5)` have separate
lifts but no common lift, since their reductions modulo two disagree.
-/

open CategoryTheory Limits MonoidalCategory firstOrderInfinitesimals
open scoped AddMonObj RingObj

noncomputable section

namespace SquareZeroIndexedProductFactorMorphismImageTest

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev D (A : Type) [CommRing A] := firstOrderInfinitesimals A
private abbrev R : Bool → Type := fun _ ↦ DualNumber ℤ
private def modulus (label : Bool) : ℕ := if label then 6 else 4
private abbrev S (label : Bool) := DualNumber (ZMod (modulus label))
private abbrev P := (label : Bool) → R label
private abbrev Q := (label : Bool) → S label
private abbrev selector : Bool → Bool := fun _ ↦ false

private def reduction (label : Bool) : DualNumber ℤ →+* S label where
  toFun z := ⟨z.fst, z.snd⟩
  map_zero' := by apply TrivSqZeroExt.ext <;> simp
  map_one' := by apply TrivSqZeroExt.ext <;> simp
  map_add' x y := by apply TrivSqZeroExt.ext <;> simp <;> rfl
  map_mul' x y := by apply TrivSqZeroExt.ext <;> simp <;> rfl

private abbrev f (label : Bool) : R (selector label) ⟶ S label := ↾reduction label
private instance (label : Bool) : IsRingHom (f label) where
  zero_hom := ConcreteCategory.hom_ext _ _ fun _ ↦ map_zero (reduction label)
  one_hom := ConcreteCategory.hom_ext _ _ fun _ ↦ map_one (reduction label)
  add_hom := ConcreteCategory.hom_ext _ _ fun z ↦ map_add (reduction label) z.1 z.2
  mul_hom := ConcreteCategory.hom_ext _ _ fun z ↦ map_mul (reduction label) z.1 z.2

private abbrev proj {K : Type} {V : K → Type} (label : K) : ((k : K) → V k) ⟶ V label :=
  ↾fun z ↦ z label

private instance {K : Type} {V : K → Type} [∀ k, CommRing (V k)] (label : K) :
    IsRingHom (proj (V := V) label) where
  zero_hom := rfl
  one_hom := rfl
  add_hom := rfl
  mul_hom := rfl

private def carrierLimit {K : Type} (V : K → Type) :
    IsLimit (Fan.mk ((k : K) → V k) (proj (V := V))) :=
  Fan.IsLimit.mk _ (fun s ↦ ↾fun z k ↦ s.proj k z) (fun _ _ ↦ rfl) (fun _ _ hm ↦ by
    apply ConcreteCategory.hom_ext
    intro z
    funext k
    exact ConcreteCategory.congr_hom (hm k) z)

private abbrev p := proj (V := R)
private abbrev q := proj (V := S)
private abbrev actual : D P ⟶ D Q := indexedDiskFactorMorphism selector p q f (carrierLimit S)

private abbrev one := 𝟙_ Type

private def disk {A : Type} [CommRing A] (a : A) (ha : a * a = 0) : D A :=
  firstOrderInfinitesimals.lift (T := one) (↾fun _ ↦ a)
    (ConcreteCategory.hom_ext _ _ (fun _ ↦ ha)) PUnit.unit

private theorem disk_coord {A : Type} [CommRing A] (a : A) (ha : a * a = 0) :
    ι A (disk a ha) = a := by
  let g : one ⟶ A := ↾fun _ ↦ a
  have hg : g * g = 0 := ConcreteCategory.hom_ext _ _ (fun _ ↦ ha)
  exact ConcreteCategory.congr_hom (lift_ι g hg) PUnit.unit

private def sourceRaw (n : ℤ) : P := fun label ↦ TrivSqZeroExt.inr (if label then 7 else n)
private theorem sourceSq (n : ℤ) : sourceRaw n * sourceRaw n = 0 := by
  funext label
  exact TrivSqZeroExt.inr_mul_inr ℤ _ _
private def source (n : ℤ) : D P := disk (sourceRaw n) (sourceSq n)

private def targetRaw (a b : ℤ) (label : Bool) : S label :=
  TrivSqZeroExt.inr ((if label then b else a : ℤ) : ZMod (modulus label))
private theorem targetSq (a b : ℤ) : targetRaw a b * targetRaw a b = 0 := by
  funext label
  exact TrivSqZeroExt.inr_mul_inr (ZMod (modulus label)) _ _
private def target (a b : ℤ) : D Q := disk (targetRaw a b) (targetSq a b)

-- Read the original disk map via the carrier fan, without the image criterion.
private theorem actual_coord (z : D P) (label : Bool) :
    (ι Q (actual z)) label = reduction label ((ι P z) false) := by
  let r : P ⟶ Q := factorMorphismCarrierLift selector p q f (carrierLimit S)
  let := isRingHom_factorMorphismCarrierLift selector p q f (carrierLimit S)
  have hm : actual ≫ ι Q = ι P ≫ r := map_ι r
  have hj : r ≫ q label = p false ≫ f label := Fan.IsLimit.fac (carrierLimit S) _ label
  exact (congrArg (fun k : D P ⟶ Q ↦ k z label) hm).trans
    (ConcreteCategory.congr_hom hj (ι P z))

private theorem reduction_inr (n : ℤ) (label : Bool) :
    reduction label (TrivSqZeroExt.inr n) = TrivSqZeroExt.inr (n : ZMod (modulus label)) := by
  apply TrivSqZeroExt.ext
  · change ((0 : ℤ) : ZMod (modulus label)) = 0
    exact Int.cast_zero
  · rfl

private theorem actual_source (n : ℤ) (label : Bool) :
    (ι Q (actual (source n))) label = TrivSqZeroExt.inr (n : ZMod (modulus label)) :=
  (actual_coord _ label).trans ((congrArg (fun v : P ↦ reduction label (v false))
    (disk_coord (sourceRaw n) (sourceSq n))).trans (reduction_inr n label))

example : (ι Q (actual (source 11)) false).snd = 3 ∧
    (ι Q (actual (source 11)) true).snd = 5 :=
  ⟨(congrArg TrivSqZeroExt.snd (actual_source 11 false)).trans rfl,
    (congrArg TrivSqZeroExt.snd (actual_source 11 true)).trans rfl⟩

example : target 3 5 ∈ Set.range actual := by
  refine ⟨source 11, ?_⟩
  have hι := (mono_iff_injective (ι Q)).mp inferInstance
  apply hι
  funext label
  refine (actual_source 11 label).trans ?_
  refine Eq.trans ?_ (congrArg (fun v : Q ↦ v label) (disk_coord _ (targetSq 3 5))).symm
  cases label <;> rfl

private theorem separate (n : ℤ) (label : Bool) :
    ι (S label) (map (f label) (disk (TrivSqZeroExt.inr n : DualNumber ℤ)
      (TrivSqZeroExt.inr_mul_inr ℤ n n))) = TrivSqZeroExt.inr (n : ZMod (modulus label)) :=
  (ConcreteCategory.congr_hom (map_ι (f label)) _).trans
    ((congrArg (reduction label) (disk_coord _ (TrivSqZeroExt.inr_mul_inr ℤ n n))).trans
      (reduction_inr n label))

example (label : Bool) : map (q label) (target 2 5) ∈ Set.range (map (f label)) := by
  let n : ℤ := if label then 5 else 2
  refine ⟨disk (TrivSqZeroExt.inr n : DualNumber ℤ) (TrivSqZeroExt.inr_mul_inr ℤ n n), ?_⟩
  apply (mono_iff_injective (ι (S label))).mp inferInstance
  exact (separate n label).trans
    ((ConcreteCategory.congr_hom (map_ι (q label)) _).trans
      (congrArg (fun v : Q ↦ v label) (disk_coord _ (targetSq 2 5)))).symm

private def modTwo (label : Bool) : ZMod (modulus label) →+* ZMod 2 :=
  ZMod.castHom (by cases label <;> decide : 2 ∣ modulus label) (ZMod 2)

private theorem modTwo_cast (label : Bool) (n : ℤ) :
    modTwo label (n : ZMod (modulus label)) = (n : ZMod 2) :=
  DFunLike.congr_fun (Subsingleton.elim
    ((modTwo label).comp (Int.castRingHom (ZMod (modulus label))))
    (Int.castRingHom (ZMod 2))) n

example : target 2 5 ∉ Set.range actual := by
  rintro ⟨z, hz⟩
  let n := ((ι P z) false).snd
  have h (label : Bool) : (n : ZMod 2) = modTwo label (targetRaw 2 5 label).snd := by
    have hc := (actual_coord z label).symm.trans
      ((congrArg (fun d : D Q ↦ (ι Q d) label) hz).trans
        (congrArg (fun v : Q ↦ v label) (disk_coord _ (targetSq 2 5))))
    exact (modTwo_cast label n).symm.trans (congrArg (fun d : S label ↦ modTwo label d.snd) hc)
  have hn : (0 : ZMod 2) = 1 := (h false).symm.trans (h true)
  exact zero_ne_one hn

private abbrev emptyFactors : Empty → Type := fun _ ↦ DualNumber ℤ
private abbrev emptySelector : Empty → Bool := fun label ↦ nomatch label
private abbrev emptyMap (label : Empty) : R (emptySelector label) ⟶ emptyFactors label :=
  𝟙 _
private instance (label : Empty) : IsRingHom (emptyMap label) := inferInstance

-- With no selected labels, the condition is vacuous for every point of the target disk.
example (y : D ((label : Empty) → emptyFactors label)) :
    y ∈ Set.range
      (indexedDiskFactorMorphism emptySelector p (proj (V := emptyFactors)) emptyMap
        (carrierLimit emptyFactors)) := by
  apply (mem_range_indexedDiskFactorMorphism_iff emptySelector p (proj (V := emptyFactors))
    emptyMap (carrierLimit R) (carrierLimit emptyFactors) y).mpr
  rintro _ ⟨label, _⟩
  exact label.elim

-- The actual map sends the independently chosen source point to the only target point.
example (y : D ((label : Empty) → emptyFactors label)) :
    indexedDiskFactorMorphism emptySelector p (proj (V := emptyFactors)) emptyMap
      (carrierLimit emptyFactors) (source 11) = y := by
  apply (mono_iff_injective (ι ((label : Empty) → emptyFactors label))).mp inferInstance
  funext label
  exact label.elim

end SquareZeroIndexedProductFactorMorphismImageTest
