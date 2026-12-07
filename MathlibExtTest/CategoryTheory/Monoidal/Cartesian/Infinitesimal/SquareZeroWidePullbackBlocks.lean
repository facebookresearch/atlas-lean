/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroWidePullbackBlocks
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.Algebra.Ring.Pi
import Mathlib.Algebra.Ring.Prod
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic

/-!
Two populated blocks of sizes two and one reduce from `ZMod 36` to `ZMod 4`.
The third block is empty. The inverse still constructs its nonzero base point.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory firstOrderInfinitesimals
open scoped RingObj

namespace SquareZeroWidePullbackBlocksTest

attribute [local instance] PointwiseRingTest.typeRingObj

private abbrev B := ZMod 4
private abbrev F := ZMod 36
private abbrev I := Fin 3
private abbrev J (i : I) := Fin (![2, 1, 0] i)
private abbrev K := Σ i, J i
private abbrev reduce : F →+* B := ZMod.castHom (by decide : 4 ∣ 36) B

private def internal {A A' : Type} [Ring A] [Ring A'] (g : A →+* A') :
    RingObjCat.mk A ⟶ RingObjCat.mk A' where
  hom := ↾fun x ↦ g x
  isRingHom :=
    { zero_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ g.map_zero)
      one_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ g.map_one)
      add_hom := ConcreteCategory.hom_ext _ _ (fun x ↦ g.map_add x.1 x.2)
      mul_hom := ConcreteCategory.hom_ext _ _ (fun x ↦ g.map_mul x.1 x.2) }

section Model

variable {L : Type} {A : L → Type} [∀ j, Ring (A j)] (a : ∀ j, A j →+* B)

private def compatibleRing : Subring (B × (∀ j, A j)) where
  carrier := {x | ∀ j, a j (x.2 j) = x.1}
  zero_mem' j := (a j).map_zero
  one_mem' j := (a j).map_one
  add_mem' {x y} hx hy j := by
    change a j (x.2 j + y.2 j) = x.1 + y.1
    rw [map_add, hx j, hy j]
  mul_mem' {x y} hx hy j := by
    change a j (x.2 j * y.2 j) = x.1 * y.1
    rw [map_mul, hx j, hy j]
  neg_mem' {x} hx j := by
    change a j (-x.2 j) = -x.1
    rw [map_neg, hx j]

private abbrev P := ↥(compatibleRing a)

private def base : P a →+* B where
  toFun x := x.val.1
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private def leg (j : L) : P a →+* A j where
  toFun x := x.val.2 j
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private theorem condition (j : L) : (internal (leg a j)).hom ≫ (internal (a j)).hom =
    (internal (base a)).hom := ConcreteCategory.hom_ext _ _ fun x ↦ x.property j

private def carrierLimit : IsLimit (WidePullbackCone.mk (internal (base a)).hom
    (fun j ↦ (internal (leg a j)).hom) (condition a)) := by
  refine WidePullbackCone.IsLimit.mk _ (fun s ↦ ↾fun x ↦ ⟨(s.base x, fun j ↦ s.π j x),
    fun j ↦ congrArg (fun g : s.pt ⟶ B ↦ g x) (s.condition j)⟩) ?_ ?_ ?_
  · intro s
    rfl
  · intro s j
    rfl
  · intro s m hb hp
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    exact Prod.ext (congrArg (fun g : s.pt ⟶ B ↦ g x) hb)
      (funext fun j ↦ congrArg (fun g : s.pt ⟶ A j ↦ g x) (hp j))

private def supplied (x : B) (y : ∀ j, A j) (h : ∀ j, a j (y j) = x) : P a := ⟨(x, y), h⟩

private theorem supplied_sq (x : B) (y : ∀ j, A j) (h : ∀ j, a j (y j) = x)
    (hx : x * x = 0) (hy : ∀ j, y j * y j = 0) : supplied a x y h * supplied a x y h = 0 :=
  Subtype.ext (Prod.ext hx (funext hy))

end Model

private abbrev ar (i : I) (_ : J i) := reduce
private abbrev tips (i : I) := P (ar i)
private abbrev groupedAr (i : I) := base (ar i)
private abbrev flatAr (_ : K) := reduce
private abbrev Grouped := P groupedAr
private abbrev Flat := P flatAr
private abbrev f (i : I) (j : J i) := internal (ar i j)
private abbrev b (i : I) := internal (groupedAr i)
private abbrev p (i : I) (j : J i) := internal (leg (ar i) j)
private abbrev c := internal (base groupedAr)
private abbrev q (i : I) := internal (leg groupedAr i)
private abbrev d := internal (base flatAr)
private abbrev r (j : K) := internal (leg flatAr j)
private abbrev ringIso := wideRingBlockIso f b p (fun i ↦ condition (ar i)) c q
  (condition groupedAr) d r (condition flatAr) (fun i ↦ carrierLimit (ar i))
  (carrierLimit groupedAr) (carrierLimit flatAr)

private abbrev diskLimit {L : Type} {A : L → Type} [∀ j, Ring (A j)] (a : ∀ j, A j →+* B) :=
  wideRingDiskConeIsLimit (fun j ↦ internal (a j)) (internal (base a))
    (fun j ↦ internal (leg a j)) (condition a) (carrierLimit a)
private abbrev diskIso := wideDiskBlockIso f b p (fun i ↦ condition (ar i)) c q
  (condition groupedAr) d r (condition flatAr) (fun i ↦ diskLimit (ar i))
  (diskLimit groupedAr) (diskLimit flatAr)

private def firstValues (k : K) : F := if k.1 = 0 then (if k.2.val = 0 then 6 else 18) else 30
private def nextValues (k : K) : F := if k.1 = 0 then (if k.2.val = 0 then 30 else 6) else 18
private theorem firstBase : ∀ k, reduce (firstValues k) = 2 := by decide
private theorem nextBase : ∀ k, reduce (nextValues k) = 2 := by decide
private theorem firstSq : ∀ k, firstValues k * firstValues k = 0 := by decide
private theorem nextSq : ∀ k, nextValues k * nextValues k = 0 := by decide
private theorem twoSq : (2 : B) * 2 = 0 := by decide

private def blockPoint (i : I) : tips i :=
  supplied (ar i) 2 (fun j ↦ firstValues ⟨i, j⟩) (fun j ↦ firstBase ⟨i, j⟩)
private theorem blockPointSq (i : I) : blockPoint i * blockPoint i = 0 :=
  supplied_sq _ _ _ _ twoSq (fun j ↦ firstSq ⟨i, j⟩)
private def groupedPoint : Grouped := supplied groupedAr 2 blockPoint (fun _ ↦ rfl)
private def flatPoint : Flat := supplied flatAr 2 nextValues nextBase

private def diskPoint {A : Type} [Ring A] (x : A) (hx : x * x = 0) :
    𝟙_ Type ⟶ firstOrderInfinitesimals A :=
  lift (↾fun _ ↦ x) (ConcreteCategory.hom_ext _ _ (fun _ ↦ hx))
private theorem diskRead {A : Type} [Ring A] (x : A) (hx : x * x = 0) :
    ι A (diskPoint x hx PUnit.unit) = x := by
  change (diskPoint x hx ≫ ι A) PUnit.unit = x
  rw [diskPoint, lift_ι]
  rfl

private abbrev x := diskPoint groupedPoint (supplied_sq _ _ _ _ twoSq blockPointSq) PUnit.unit
private abbrev y := diskPoint flatPoint (supplied_sq _ _ _ _ twoSq nextSq) PUnit.unit

private theorem mapRead {A A' : Type} [Ring A] [Ring A'] (g : A ⟶ A') [IsRingHom g]
    (v : firstOrderInfinitesimals A) : ι A' (map g v) = g (ι A v) :=
  ConcreteCategory.congr_hom (map_ι g) v

private theorem ringForward (v : Grouped) : ringIso.hom.hom v =
    supplied flatAr (base groupedAr v) (fun k ↦ leg (ar k.1) k.2 (leg groupedAr k.1 v))
      (fun k ↦ ((leg groupedAr k.1 v).property k.2).trans (v.property k.1)) := rfl

private theorem ringBackward (v : Flat) : (ringIso.inv.hom v).val =
    (base flatAr v, fun i ↦ supplied (ar i) (base flatAr v)
      (fun j ↦ leg flatAr ⟨i, j⟩ v) (fun j ↦ v.property ⟨i, j⟩)) := rfl

private abbrev j₀ : K := ⟨0, ⟨0, by decide⟩⟩
private abbrev j₁ : K := ⟨0, ⟨1, by decide⟩⟩
private abbrev j₂ : K := ⟨1, ⟨0, by decide⟩⟩

private theorem xRead : ι Grouped x = groupedPoint := diskRead _ _
private theorem yRead : ι Flat y = flatPoint := diskRead _ _

example : (ι Flat (map ringIso.hom.hom x)).val.1 = 2 ∧
    (ι Flat (map ringIso.hom.hom x)).val.2 j₀ = 6 ∧
    (ι Flat (map ringIso.hom.hom x)).val.2 j₁ = 18 ∧
    (ι Flat (map ringIso.hom.hom x)).val.2 j₂ = 30 := by
  simp only [mapRead, xRead]
  decide

example : (ι Grouped (map ringIso.inv.hom y)).val.1 = 2 ∧
    ((ι Grouped (map ringIso.inv.hom y)).val.2 0).val.2 j₀.2 = 30 ∧
    ((ι Grouped (map ringIso.inv.hom y)).val.2 0).val.2 j₁.2 = 6 ∧
    ((ι Grouped (map ringIso.inv.hom y)).val.2 1).val.2 j₂.2 = 18 ∧
    ((ι Grouped (map ringIso.inv.hom y)).val.2 2).val.1 = 2 := by
  simp only [mapRead, yRead]
  decide

private abbrev flattenedDiskLimit :=
  WidePullbackCone.flattenBlocksIsLimit (I := I) (J := J)
    (R := fun _ _ ↦ firstOrderInfinitesimals F) (fun i j ↦ map (f i j).hom)
    (fun i ↦ wideRingDiskCone (f i) (b i) (p i) (condition (ar i)))
    (wideRingDiskCone b c q (condition groupedAr))
    (fun i ↦ diskLimit (ar i)) (diskLimit groupedAr)

private theorem diskForwardBase : diskIso.hom ≫ map d.hom = map c.hom :=
  IsLimit.conePointUniqueUpToIso_hom_comp flattenedDiskLimit (diskLimit flatAr) none

private theorem diskForwardFactor (j : K) :
    diskIso.hom ≫ map (r j).hom = map (q j.1).hom ≫ map (p j.1 j.2).hom :=
  IsLimit.conePointUniqueUpToIso_hom_comp flattenedDiskLimit (diskLimit flatAr) (some j)

private theorem diskBackwardBase : diskIso.inv ≫ map c.hom = map d.hom :=
  IsLimit.conePointUniqueUpToIso_inv_comp flattenedDiskLimit (diskLimit flatAr) none

private theorem diskBackwardFactor (j : K) :
    diskIso.inv ≫ map (q j.1).hom ≫ map (p j.1 j.2).hom = map (r j).hom :=
  IsLimit.conePointUniqueUpToIso_inv_comp flattenedDiskLimit (diskLimit flatAr) (some j)

private theorem readDiskForwardBase : ι B (map d.hom (diskIso.hom x)) = 2 := by
  change ((diskIso.hom ≫ map d.hom ≫ ι B) x) = 2
  rw [← Category.assoc, diskForwardBase, map_ι]
  exact congrArg (base groupedAr) xRead

private theorem readDiskForwardFactor (j : K) :
    ι F (map (r j).hom (diskIso.hom x)) = firstValues j := by
  change ((diskIso.hom ≫ map (r j).hom ≫ ι F) x) = _
  rw [← Category.assoc, diskForwardFactor, Category.assoc, map_ι, map_ι_assoc]
  exact congrArg (fun v : Grouped ↦ leg (ar j.1) j.2 (leg groupedAr j.1 v)) xRead

private theorem readDiskBackwardBase : ι B (map c.hom (diskIso.inv y)) = 2 := by
  change ((diskIso.inv ≫ map c.hom ≫ ι B) y) = 2
  rw [← Category.assoc, diskBackwardBase, map_ι]
  exact congrArg (base flatAr) yRead

private theorem readDiskBackwardFactor (j : K) :
    ι F (map (p j.1 j.2).hom (map (q j.1).hom (diskIso.inv y))) = nextValues j := by
  change ((diskIso.inv ≫ map (q j.1).hom ≫ map (p j.1 j.2).hom ≫ ι F) y) = _
  rw [← Category.assoc (map (q j.1).hom), ← Category.assoc diskIso.inv,
    diskBackwardFactor, map_ι]
  exact congrArg (leg flatAr j) yRead

example : ι B (map d.hom (diskIso.hom x)) = 2 ∧
    ι F (map (r j₀).hom (diskIso.hom x)) = 6 ∧
    ι F (map (r j₁).hom (diskIso.hom x)) = 18 ∧
    ι F (map (r j₂).hom (diskIso.hom x)) = 30 :=
  ⟨readDiskForwardBase, (readDiskForwardFactor j₀).trans (by decide),
    (readDiskForwardFactor j₁).trans (by decide), (readDiskForwardFactor j₂).trans (by decide)⟩

example : ι B (map c.hom (diskIso.inv y)) = 2 ∧
    ι F (map (p j₀.1 j₀.2).hom (map (q j₀.1).hom (diskIso.inv y))) = 30 ∧
    ι F (map (p j₁.1 j₁.2).hom (map (q j₁.1).hom (diskIso.inv y))) = 6 ∧
    ι F (map (p j₂.1 j₂.2).hom (map (q j₂.1).hom (diskIso.inv y))) = 18 :=
  ⟨readDiskBackwardBase, (readDiskBackwardFactor j₀).trans (by decide),
    (readDiskBackwardFactor j₁).trans (by decide), (readDiskBackwardFactor j₂).trans (by decide)⟩

example : ι B (map (b 2).hom (map (q 2).hom (diskIso.inv y))) = 2 := by
  let out := wideRingDiskCone b c q (condition groupedAr)
  have h : map (q 2).hom ≫ map (b 2).hom = map c.hom := out.condition 2
  have he := ConcreteCategory.congr_hom h (diskIso.inv y)
  exact (congrArg (ι B) he).trans readDiskBackwardBase

example : map ringIso.hom.hom = diskIso.hom :=
  wideRingBlockIso_disk_hom f b p (fun i ↦ condition (ar i)) c q (condition groupedAr)
    d r (condition flatAr) (fun i ↦ carrierLimit (ar i)) (carrierLimit groupedAr)
    (carrierLimit flatAr) (fun i ↦ diskLimit (ar i)) (diskLimit groupedAr) (diskLimit flatAr)

example : map ringIso.inv.hom = diskIso.inv :=
  wideRingBlockIso_disk_inv f b p (fun i ↦ condition (ar i)) c q (condition groupedAr)
    d r (condition flatAr) (fun i ↦ carrierLimit (ar i)) (carrierLimit groupedAr)
    (carrierLimit flatAr) (fun i ↦ diskLimit (ar i)) (diskLimit groupedAr) (diskLimit flatAr)

end SquareZeroWidePullbackBlocksTest
