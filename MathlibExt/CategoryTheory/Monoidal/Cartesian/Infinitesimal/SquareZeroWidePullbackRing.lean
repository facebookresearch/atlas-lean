/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroProductNaturality

/-!
# Square-zero disks of wide pullbacks of rings

The disk of a supplied carrier wide pullback identifies with the wide pullback of the
induced disk maps. The base coordinate and all factor coordinates are retained. For the
empty family, there is still a base leg, and the chosen disk pullback is isomorphic to
its base disk, not to a terminal object in general.
-/

public noncomputable section

open CategoryTheory Limits
open scoped AddMonObj RingObj

namespace CategoryTheory.firstOrderInfinitesimals

universe v u w

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {J : Type w}

local notation "HasDisk[" R "]" => HasEqualizer (𝟙 R * 𝟙 R) (0 : R ⟶ R)
local notation "D[" R "]" => firstOrderInfinitesimals R

variable {B : C} {R : J → C} [RingObj B] [∀ j, RingObj (R j)]
  [HasDisk[B]] [∀ j, HasDisk[R j]]
  (f : ∀ j, R j ⟶ B) [∀ j, IsRingHom (f j)]
  [HasWidePullback D[B] (fun j ↦ D[R j]) (fun j ↦ map (f j))]

local notation "maps" => (fun j ↦ map (f j))
local notation "Q" => widePullback D[B] (fun j ↦ D[R j]) maps
local notation "qb" => WidePullback.base maps
local notation "qπ" => WidePullback.π maps

/-- For an empty family of maps to a ring, the base leg identifies the wide pullback
of disks with the base disk. -/
def emptyDiskWidePullbackIso [IsEmpty J] : Q ≅ D[B] where
  hom := qb
  inv := WidePullback.lift (𝟙 D[B]) (fun j ↦ isEmptyElim j) (fun j ↦ isEmptyElim j)
  hom_inv_id := by
    apply WidePullback.hom_ext maps
    · intro j
      exact isEmptyElim j
    · rw [Category.assoc, WidePullback.lift_base, Category.comp_id, Category.id_comp]
  inv_hom_id := WidePullback.lift_base _ _ _ _

variable {f} {P : C} [RingObj P] [HasDisk[P]]
  {b : P ⟶ B} {p : ∀ j, P ⟶ R j} [IsRingHom b] [∀ j, IsRingHom (p j)]
  (hp : ∀ j, p j ≫ f j = b) (h : IsLimit (WidePullbackCone.mk b p hp))

private def wideDiskForward : D[P] ⟶ Q :=
  WidePullback.lift (map b) (fun j ↦ map (p j)) (by
    intro j
    apply firstOrderInfinitesimals.hom_ext
    simp only [Category.assoc, map_ι, map_ι_assoc, hp j])

private theorem wideDiskForward_base : wideDiskForward hp ≫ qb = map b :=
  WidePullback.lift_base _ _ _ _

private theorem wideDiskForward_π (j : J) : wideDiskForward hp ≫ qπ j = map (p j) :=
  WidePullback.lift_π _ _ _ _ j

private def wideCarrierCoordinate : Q ⟶ P :=
  WidePullbackCone.IsLimit.lift h (qb ≫ ι B) (fun j ↦ qπ j ≫ ι (R j)) (by
    intro j
    have hleg := congrArg (fun k : Q ⟶ D[B] ↦ k ≫ ι B) (WidePullback.π_arrow maps j)
    simpa only [Category.assoc, map_ι] using hleg)

omit [RingObj P] [HasDisk[P]] [IsRingHom b] [∀ j, IsRingHom (p j)] in
private theorem wideCarrierCoordinate_base : wideCarrierCoordinate hp h ≫ b = qb ≫ ι B :=
  WidePullbackCone.IsLimit.lift_base h _ _ _

omit [RingObj P] [HasDisk[P]] [IsRingHom b] [∀ j, IsRingHom (p j)] in
private theorem wideCarrierCoordinate_π (j : J) :
    wideCarrierCoordinate hp h ≫ p j = qπ j ≫ ι (R j) :=
  WidePullbackCone.IsLimit.lift_π h _ _ _ j

omit [HasDisk[P]] in
private theorem wideCarrierCoordinate_sq : wideCarrierCoordinate hp h * wideCarrierCoordinate hp h =
    0 := by
  apply WidePullbackCone.IsLimit.hom_ext h
  · change (_ * _) ≫ b = 0 ≫ b
    rw [MonObj.mul_comp, wideCarrierCoordinate_base, AddMonObj.zero_comp, comp_ι_mul_comp_ι]
  · intro j
    change (_ * _) ≫ p j = 0 ≫ p j
    rw [MonObj.mul_comp, wideCarrierCoordinate_π, AddMonObj.zero_comp, comp_ι_mul_comp_ι]

private def wideDiskBackward : Q ⟶ D[P] :=
  lift (wideCarrierCoordinate hp h) (wideCarrierCoordinate_sq hp h)

private theorem wideDiskBackward_base : wideDiskBackward hp h ≫ ι P ≫ b = qb ≫ ι B := by
  rw [← Category.assoc, wideDiskBackward, lift_ι, wideCarrierCoordinate_base]

private theorem wideDiskBackward_π (j : J) : wideDiskBackward hp h ≫ ι P ≫ p j =
    qπ j ≫ ι (R j) := by
  rw [← Category.assoc, wideDiskBackward, lift_ι, wideCarrierCoordinate_π]

/-- The disk of a supplied carrier wide pullback of ring maps identifies with the chosen
wide pullback of their induced disk maps. -/
def diskWidePullbackIso : D[P] ≅ Q where
  hom := wideDiskForward hp
  inv := wideDiskBackward hp h
  hom_inv_id := by
    apply firstOrderInfinitesimals.hom_ext
    apply WidePullbackCone.IsLimit.hom_ext h
    · change ((wideDiskForward hp ≫ wideDiskBackward hp h) ≫ ι P) ≫ b = (𝟙 D[P] ≫ ι P) ≫ b
      simp only [Category.assoc, wideDiskBackward_base, Category.id_comp]
      rw [← Category.assoc (wideDiskForward hp) qb, wideDiskForward_base, map_ι]
    · intro j
      change ((wideDiskForward hp ≫ wideDiskBackward hp h) ≫ ι P) ≫ p j =
        (𝟙 D[P] ≫ ι P) ≫ p j
      simp only [Category.assoc, wideDiskBackward_π, Category.id_comp]
      rw [← Category.assoc (wideDiskForward hp) (qπ j), wideDiskForward_π, map_ι]
  inv_hom_id := by
    apply WidePullback.hom_ext maps
    · intro j
      apply firstOrderInfinitesimals.hom_ext
      simp only [Category.assoc, Category.id_comp]
      rw [← Category.assoc (wideDiskForward hp) (qπ j), wideDiskForward_π, map_ι,
        wideDiskBackward_π]
    · apply firstOrderInfinitesimals.hom_ext
      simp only [Category.assoc, Category.id_comp]
      rw [← Category.assoc (wideDiskForward hp) qb, wideDiskForward_base, map_ι,
        wideDiskBackward_base]

/-- The base projection of the forward comparison is induced by the carrier base map. -/
@[reassoc (attr := simp)]
theorem diskWidePullbackIso_hom_base : (diskWidePullbackIso hp h).hom ≫ qb = map b :=
  wideDiskForward_base hp

/-- Each factor projection of the forward comparison is the induced disk map. -/
@[reassoc (attr := simp)]
theorem diskWidePullbackIso_hom_π (j : J) : (diskWidePullbackIso hp h).hom ≫ qπ j = map (p j) :=
  wideDiskForward_π hp j

/-- The inverse comparison recovers the base coordinate under the carrier base map. -/
@[reassoc (attr := simp)]
theorem diskWidePullbackIso_inv_base : (diskWidePullbackIso hp h).inv ≫ ι P ≫ b = qb ≫ ι B :=
  wideDiskBackward_base hp h

/-- The inverse comparison recovers each factor coordinate under its carrier projection. -/
@[reassoc (attr := simp)]
theorem diskWidePullbackIso_inv_π (j : J) : (diskWidePullbackIso hp h).inv ≫ ι P ≫ p j =
    qπ j ≫ ι (R j) := wideDiskBackward_π hp h j

end CategoryTheory.firstOrderInfinitesimals
