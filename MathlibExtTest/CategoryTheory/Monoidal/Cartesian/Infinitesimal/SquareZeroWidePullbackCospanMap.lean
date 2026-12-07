/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroWidePullbackCospanMap
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.Algebra.Ring.Pi
import Mathlib.Algebra.Ring.Prod
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
Reduction from modulus 180 to 36 on the factors is compatible with reduction from
modulus 12 to 4 on the base. The tuple with coordinates `(30, 90, 150)` over `6`
is square-zero. Selecting `(2, 0, 2, 0)` and then reducing gives `(6, 30, 6, 30)`
over `2`. An empty target still records that changed base coordinate.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory firstOrderInfinitesimals
open scoped RingObj

namespace SquareZeroWidePullbackCospanMapTest

attribute [local instance] PointwiseRingTest.typeRingObj

private abbrev D (A : Type) [Ring A] := firstOrderInfinitesimals A

private def internal {A A' : Type} [Ring A] [Ring A'] (f : A →+* A') :
    RingObjCat.mk A ⟶ RingObjCat.mk A' where
  hom := ↾fun x ↦ f x
  isRingHom :=
    { zero_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ f.map_zero)
      one_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ f.map_one)
      add_hom := ConcreteCategory.hom_ext _ _ (fun x ↦ f.map_add x.1 x.2)
      mul_hom := ConcreteCategory.hom_ext _ _ (fun x ↦ f.map_mul x.1 x.2) }

section Carrier

variable {B F : Type} [Ring B] [Ring F] (r : F →+* B) (J : Type)

private def compatibleRing : Subring (B × (J → F)) where
  carrier := {x | ∀ j, r (x.2 j) = x.1}
  zero_mem' j := r.map_zero
  one_mem' j := r.map_one
  add_mem' {a b} ha hb j := by
    change r (a.2 j + b.2 j) = a.1 + b.1
    rw [map_add, ha j, hb j]
  mul_mem' {a b} ha hb j := by
    change r (a.2 j * b.2 j) = a.1 * b.1
    rw [map_mul, ha j, hb j]
  neg_mem' {a} ha j := by
    change r (-a.2 j) = -a.1
    rw [map_neg, ha j]

private abbrev P := ↥(compatibleRing r J)

private def toBase : P r J →+* B where
  toFun x := x.val.1
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private def toFactor (j : J) : P r J →+* F where
  toFun x := x.val.2 j
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private abbrev base := internal (toBase r J)
private abbrev factor (j : J) := internal (toFactor r J j)
private abbrev legs (_ : J) := internal r
private theorem compatible (j : J) : (factor r J j).hom ≫ (legs r J j).hom = (base r J).hom :=
  ConcreteCategory.hom_ext _ _ (fun t ↦ t.property j)

private def carrierLimit :
    IsLimit (WidePullbackCone.mk (base r J).hom (fun j ↦ (factor r J j).hom) (compatible r J)) := by
  refine WidePullbackCone.IsLimit.mk _ (fun s ↦ ↾fun x ↦ ⟨(s.base x, fun j ↦ s.π j x),
    fun j ↦ congrArg (fun k : s.pt ⟶ B ↦ k x) (s.condition j)⟩) ?_ ?_ ?_
  · intro s
    rfl
  · intro s j
    rfl
  · intro s m hb hp
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    exact Prod.ext (congrArg (fun k : s.pt ⟶ B ↦ k x) hb)
      (funext fun j ↦ congrArg (fun k : s.pt ⟶ F ↦ k x) (hp j))

private abbrev arrows (j : J) := map (legs r J j).hom
private abbrev W := widePullback (D B) (fun _ : J ↦ D F) (arrows r J)
private abbrev comparison : D (P r J) ≅ W r J :=
  diskWidePullbackIso (compatible r J) (carrierLimit r J)

private theorem comparisonBase :
    (comparison r J).hom ≫ WidePullback.base (arrows r J) ≫ ι B = ι (P r J) ≫ (base r J).hom :=
  (diskWidePullbackIso_hom_base_assoc (compatible r J) (carrierLimit r J) (ι B)).trans
    (map_ι (base r J).hom)

private theorem comparisonFactor (j : J) :
    (comparison r J).hom ≫ WidePullback.π (arrows r J) j ≫ ι F =
      ι (P r J) ≫ (factor r J j).hom :=
  (diskWidePullbackIso_hom_π_assoc (compatible r J) (carrierLimit r J) j (ι F)).trans
    (map_ι (factor r J j).hom)

end Carrier

private abbrev B₀ := ZMod 12
private abbrev B₁ := ZMod 4
private abbrev F₀ := ZMod 180
private abbrev F₁ := ZMod 36
private abbrev I := Fin 3
private abbrev r₀ : F₀ →+* B₀ := ZMod.castHom (by decide : 12 ∣ 180) B₀
private abbrev r₁ : F₁ →+* B₁ := ZMod.castHom (by decide : 4 ∣ 36) B₁
private abbrev g : B₀ →+* B₁ := ZMod.castHom (by decide : 4 ∣ 12) B₁
private abbrev k : F₀ →+* F₁ := ZMod.castHom (by decide : 36 ∣ 180) F₁

private theorem compat : internal k ≫ internal r₁ = internal r₀ ≫ internal g := by
  apply RingObjCat.hom_ext
  apply ConcreteCategory.hom_ext
  intro x
  change r₁ (k x) = g (r₀ x)
  exact DFunLike.congr_fun (RingHom.ext_zmod (r₁.comp k) (g.comp r₀)) x

private def value (i : I) : F₀ := if i = 0 then 30 else if i = 1 then 90 else 150
private theorem value_sq (i : I) : value i * value i = 0 := by fin_cases i <;> decide
private theorem value_base (i : I) : r₀ (value i) = 6 := by fin_cases i <;> decide
private def source : P r₀ I := ⟨(6, value), value_base⟩
private theorem source_sq : source * source = 0 :=
  Subtype.ext (Prod.ext (by decide : (6 : B₀) * 6 = 0) (funext value_sq))

private abbrev T := 𝟙_ Type
private def point : T ⟶ D (P r₀ I) :=
  lift (↾fun _ ↦ source) (ConcreteCategory.hom_ext _ _ (fun _ ↦ source_sq))
private theorem point_coord : ι (P r₀ I) (point PUnit.unit) = source := by
  change (point ≫ ι (P r₀ I)) PUnit.unit = source
  rw [point, lift_ι]
  rfl

private abbrev carrierMap {J : Type} (sel : J → I) :=
  wideRingPullbackCospanMap sel (f := legs r₀ I) (f' := legs r₁ J) (internal g) (fun _ ↦ internal k)
    (fun _ ↦ compat) (base r₀ I) (factor r₀ I) (compatible r₀ I)
    (base r₁ J) (factor r₁ J) (compatible r₁ J) (carrierLimit r₁ J)

private abbrev diskMap {J : Type} (sel : J → I) :=
  diskWidePullbackCospanMap sel (f := legs r₀ I) (f' := legs r₁ J) (internal g)
    (fun _ ↦ internal k) (fun _ ↦ compat)

private def carrierFirst {J : Type} (sel : J → I) : T ⟶ W r₁ J :=
  point ≫ map (carrierMap sel).hom ≫ (comparison r₁ J).hom
private def diskFirst {J : Type} (sel : J → I) : T ⟶ W r₁ J :=
  point ≫ (comparison r₀ I).hom ≫ diskMap sel

private def readBase {J : Type} (path : T ⟶ W r₁ J) : B₁ :=
  (path ≫ WidePullback.base (arrows r₁ J) ≫ ι B₁) PUnit.unit
private def readFactor {J : Type} (path : T ⟶ W r₁ J) (j : J) : F₁ :=
  (path ≫ WidePullback.π (arrows r₁ J) j ≫ ι F₁) PUnit.unit

-- Read the carrier-first path through the actual ring lift and the original disk comparison.
private theorem carrierBase {J : Type} (sel : J → I) : readBase (carrierFirst sel) = g 6 := by
  have h : (carrierMap sel).hom ≫ (base r₁ J).hom = (base r₀ I).hom ≫ (internal g).hom := by
    unfold carrierMap wideRingPullbackCospanMap
    exact congrArg RingObjCat.Hom.hom (wideRingPullbackSelect_base (id : J → J) _ _ _ _ _ _ _)
  have he : map (carrierMap sel).hom ≫ ι (P r₁ J) ≫ (base r₁ J).hom =
      ι (P r₀ I) ≫ (base r₀ I).hom ≫ (internal g).hom := by
    rw [← Category.assoc, map_ι, Category.assoc, h]
  have hpath := (congrArg (fun m : D (P r₁ J) ⟶ B₁ ↦ point ≫ map (carrierMap sel).hom ≫ m)
    (comparisonBase r₁ J)).trans (congrArg (fun m : D (P r₀ I) ⟶ B₁ ↦ point ≫ m) he)
  exact (ConcreteCategory.congr_hom hpath PUnit.unit).trans
    (congrArg (fun x : P r₀ I ↦ g ((base r₀ I).hom x)) point_coord)

private theorem carrierFactor {J : Type} (sel : J → I) (j : J) :
    readFactor (carrierFirst sel) j = k (value (sel j)) := by
  have h : (carrierMap sel).hom ≫ (factor r₁ J j).hom =
      (factor r₀ I (sel j)).hom ≫ (internal k).hom := by
    unfold carrierMap wideRingPullbackCospanMap
    exact congrArg RingObjCat.Hom.hom (wideRingPullbackSelect_π (id : J → J) _ _ _ _ _ _ _ j)
  have he : map (carrierMap sel).hom ≫ ι (P r₁ J) ≫ (factor r₁ J j).hom =
      ι (P r₀ I) ≫ (factor r₀ I (sel j)).hom ≫ (internal k).hom := by
    rw [← Category.assoc, map_ι, Category.assoc, h]
  have hpath := (congrArg (fun m : D (P r₁ J) ⟶ F₁ ↦ point ≫ map (carrierMap sel).hom ≫ m)
    (comparisonFactor r₁ J j)).trans (congrArg (fun m : D (P r₀ I) ⟶ F₁ ↦ point ≫ m) he)
  exact (ConcreteCategory.congr_hom hpath PUnit.unit).trans
    (congrArg (fun x : P r₀ I ↦ k ((factor r₀ I (sel j)).hom x)) point_coord)

-- On the other path, unfold the disk lift and evaluate its native projections.
private theorem diskBase {J : Type} (sel : J → I) : readBase (diskFirst sel) = g 6 := by
  have h : diskMap sel ≫ WidePullback.base (arrows r₁ J) ≫ ι B₁ =
      WidePullback.base (arrows r₀ I) ≫ ι B₀ ≫ (internal g).hom := by
    unfold diskMap diskWidePullbackCospanMap
    rw [WidePullback.lift_base_assoc, Category.assoc, map_ι]
  have h' : (comparison r₀ I).hom ≫ WidePullback.base (arrows r₀ I) ≫ ι B₀ ≫
      (internal g).hom = ι (P r₀ I) ≫ (base r₀ I).hom ≫ (internal g).hom := by
    have h := congrArg (· ≫ (internal g).hom) (comparisonBase r₀ I)
    simpa only [Category.assoc] using h
  have hpath := (congrArg (fun m : W r₀ I ⟶ B₁ ↦ point ≫ (comparison r₀ I).hom ≫ m) h).trans
    (congrArg (fun m : D (P r₀ I) ⟶ B₁ ↦ point ≫ m) h')
  exact (ConcreteCategory.congr_hom hpath PUnit.unit).trans
    (congrArg (fun x : P r₀ I ↦ g ((base r₀ I).hom x)) point_coord)

private theorem diskFactor {J : Type} (sel : J → I) (j : J) :
    readFactor (diskFirst sel) j = k (value (sel j)) := by
  have h : diskMap sel ≫ WidePullback.π (arrows r₁ J) j ≫ ι F₁ =
      WidePullback.π (arrows r₀ I) (sel j) ≫ ι F₀ ≫ (internal k).hom := by
    unfold diskMap diskWidePullbackCospanMap
    rw [WidePullback.lift_π_assoc, Category.assoc, map_ι]
  have h' : (comparison r₀ I).hom ≫ WidePullback.π (arrows r₀ I) (sel j) ≫ ι F₀ ≫
      (internal k).hom = ι (P r₀ I) ≫ (factor r₀ I (sel j)).hom ≫ (internal k).hom := by
    have h := congrArg (· ≫ (internal k).hom) (comparisonFactor r₀ I (sel j))
    simpa only [Category.assoc] using h
  have hpath := (congrArg (fun m : W r₀ I ⟶ F₁ ↦ point ≫ (comparison r₀ I).hom ≫ m) h).trans
    (congrArg (fun m : D (P r₀ I) ⟶ F₁ ↦ point ≫ m) h')
  exact (ConcreteCategory.congr_hom hpath PUnit.unit).trans
    (congrArg (fun x : P r₀ I ↦ k ((factor r₀ I (sel j)).hom x)) point_coord)

private def indices : Fin 4 → I := ![2, 0, 2, 0]

example : readBase (carrierFirst indices) = 2 ∧
    readFactor (carrierFirst indices) 0 = 6 ∧ readFactor (carrierFirst indices) 1 = 30 ∧
    readFactor (carrierFirst indices) 2 = 6 ∧ readFactor (carrierFirst indices) 3 = 30 := by
  simp only [carrierBase, carrierFactor]
  decide

example : readBase (diskFirst indices) = 2 ∧
    readFactor (diskFirst indices) 0 = 6 ∧ readFactor (diskFirst indices) 1 = 30 ∧
    readFactor (diskFirst indices) 2 = 6 ∧ readFactor (diskFirst indices) 3 = 30 := by
  simp only [diskBase, diskFactor]
  decide

private def emptySelection (j : Fin 0) : I := j.elim0

example : readBase (carrierFirst emptySelection) = 2 :=
  (carrierBase emptySelection).trans (by decide)

example : readBase (diskFirst emptySelection) = 2 :=
  (diskBase emptySelection).trans (by decide)

end SquareZeroWidePullbackCospanMapTest
