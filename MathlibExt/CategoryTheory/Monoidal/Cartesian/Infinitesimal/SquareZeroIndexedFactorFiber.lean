/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroIndexedProductFactorMorphism

/-!
# Fibers of selected factor maps on square-zero disks

At a generalized stage, a point in a fiber consists of a disk point at each source
label satisfying all constraints from the occurrences of that label. A label not
selected by any target factor retains its entire disk at that stage.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped AddMonObj RingObj

namespace CategoryTheory.firstOrderInfinitesimals

universe v u i j

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {T : C}

local notation "HasDisk[" R "]" => HasEqualizer (𝟙 R * 𝟙 R) (0 : R ⟶ R)
local notation "D[" R "]" => firstOrderInfinitesimals R

section Assembly

variable {I : Type i} {P : C} {R : I → C}
  [RingObj P] [∀ i, RingObj (R i)] [HasDisk[P]] [∀ i, HasDisk[R i]]
  (p : ∀ i, P ⟶ R i) [∀ i, IsRingHom (p i)] (hp : IsLimit (Fan.mk P p))
  (x : ∀ i, T ⟶ D[R i])

private abbrev assembledCoordinate : T ⟶ P :=
  Fan.IsLimit.lift hp (fun i ↦ x i ≫ ι (R i))

omit [RingObj P] [HasDisk[P]] [∀ i, IsRingHom (p i)] in
private theorem assembledCoordinate_proj (i : I) :
    assembledCoordinate p hp x ≫ p i = x i ≫ ι (R i) :=
  Fan.IsLimit.fac hp (fun i ↦ x i ≫ ι (R i)) i

private def assembleDiskPoint : T ⟶ D[P] :=
  lift (assembledCoordinate p hp x) (by
    apply Fan.IsLimit.hom_ext hp
    intro i
    change (_ * _) ≫ p i = (0 : T ⟶ P) ≫ p i
    rw [MonObj.mul_comp, assembledCoordinate_proj, AddMonObj.zero_comp, comp_ι_mul_comp_ι])

private theorem assembleDiskPoint_proj (i : I) : assembleDiskPoint p hp x ≫ map (p i) = x i := by
  apply firstOrderInfinitesimals.hom_ext
  rw [Category.assoc, map_ι, ← Category.assoc, assembleDiskPoint, lift_ι, assembledCoordinate_proj]

include hp in
private theorem diskPoint_ext {x y : T ⟶ D[P]} (h : ∀ i, x ≫ map (p i) = y ≫ map (p i)) :
    x = y := by
  apply firstOrderInfinitesimals.hom_ext
  apply Fan.IsLimit.hom_ext hp
  intro i
  change (x ≫ ι P) ≫ p i = (y ≫ ι P) ≫ p i
  simpa only [Category.assoc, map_ι] using congrArg (· ≫ ι (R i)) (h i)

end Assembly

variable {I : Type i} {J : Type j} {P Q : C} {R : I → C} {S : J → C}
  (sel : J → I) (p : ∀ i, P ⟶ R i) (q : ∀ j, Q ⟶ S j) (f : ∀ j, R (sel j) ⟶ S j)
  (hp : IsLimit (Fan.mk P p)) (hq : IsLimit (Fan.mk Q q))
  [RingObj P] [RingObj Q] [∀ i, RingObj (R i)] [∀ j, RingObj (S j)]
  [∀ i, IsRingHom (p i)] [∀ j, IsRingHom (q j)] [∀ j, IsRingHom (f j)]
  [HasDisk[P]] [HasDisk[Q]] [∀ i, HasDisk[R i]] [∀ j, HasDisk[S j]]

/-- The disk points at one source label that map to the prescribed target components
at every selected occurrence of that label. -/
abbrev indexedDiskJointFiber (y : T ⟶ D[Q]) (i : I) :=
  { x : T ⟶ D[R i] // ∀ j (e : sel j = i),
      cast (congrArg (fun k ↦ T ⟶ D[R k]) e.symm) x ≫ map (f j) = y ≫ map (q j) }

/-- A source label with no selected occurrences contributes its full stagewise disk. -/
def indexedDiskJointFiberOmitted (y : T ⟶ D[Q]) (i : I) (h : ∀ j, sel j ≠ i) :
    indexedDiskJointFiber sel q f y i ≃ (T ⟶ D[R i]) where
  toFun := Subtype.val
  invFun x := ⟨x, fun j e ↦ (h j e).elim⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl

local notation "m" => indexedDiskFactorMorphism sel p q f hq

private theorem factorDiskProjection (j : J) : m ≫ map (q j) = map (p (sel j)) ≫ map (f j) := by
  apply firstOrderInfinitesimals.hom_ext
  have h : m ≫ ι Q ≫ q j = ι P ≫ p (sel j) ≫ f j :=
    indexedDiskReindex_ι_proj (id : J → J) (fun j ↦ p (sel j) ≫ f j) q hq j
  simpa only [Category.assoc, map_ι, map_ι_assoc] using h

/-- The fiber of the original carrier-induced disk map is the family of joint disk fibers
at the source labels. The inverse assembles the chosen coordinates in the supplied
carrier fan, then uses the native square-zero lift. -/
def indexedDiskFactorFiberEquiv (y : T ⟶ D[Q]) :
    { x : T ⟶ D[P] // x ≫ m = y } ≃ (∀ i, indexedDiskJointFiber sel q f y i) where
  toFun x i := ⟨x.val ≫ map (p i), by
    intro j e
    cases e
    exact (Category.assoc _ _ _).trans
      ((congrArg (x.val ≫ ·) (factorDiskProjection sel p q f hq j).symm).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ map (q j)) x.property)))⟩
  invFun x := ⟨assembleDiskPoint p hp (fun i ↦ (x i).val), by
    apply diskPoint_ext q hq
    intro j
    rw [Category.assoc, factorDiskProjection, ← Category.assoc, assembleDiskPoint_proj]
    exact (x (sel j)).property j rfl⟩
  left_inv x := by
    apply Subtype.ext
    apply diskPoint_ext p hp
    intro i
    exact assembleDiskPoint_proj p hp _ i
  right_inv x := by
    funext i
    apply Subtype.ext
    exact assembleDiskPoint_proj p hp _ i

end CategoryTheory.firstOrderInfinitesimals
