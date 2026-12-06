/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroProductNaturality
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-!
# Square-zero loci of pullback rings

If ring morphisms exhibit the carrier of a ring object as the pullback of a cospan, the
induced maps on the chosen square-zero equalizers exhibit the same pullback of disks.
The lift of compatible disk maps is the square-zero lift of their paired carrier coordinates.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits
open scoped AddMonObj RingObj

namespace CategoryTheory.firstOrderInfinitesimals

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]

local notation "HasDisk[" R "]" => HasEqualizer (𝟙 R * 𝟙 R) (0 : R ⟶ R)
local notation "D[" R "]" => firstOrderInfinitesimals R

variable {P R S A : C} [RingObj P] [RingObj R] [RingObj S] [RingObj A]
  [HasDisk[P]] [HasDisk[R]] [HasDisk[S]] [HasDisk[A]]
  {f : R ⟶ A} {g : S ⟶ A} {p : P ⟶ R} {q : P ⟶ S}
  [IsRingHom f] [IsRingHom g] [IsRingHom p] [IsRingHom q]
  (w : p ≫ f = q ≫ g)

/-- The native disk maps of the ring projections form a cone over the disk cospan. -/
def diskPullbackCone : PullbackCone (map f) (map g) :=
  PullbackCone.mk (map p) (map q) (by
    apply firstOrderInfinitesimals.hom_ext
    simp only [Category.assoc, map_ι, map_ι_assoc, w])

variable (h : IsLimit (PullbackCone.mk p q w))

private def pullbackCoordinate (s : PullbackCone (map f) (map g)) : s.pt ⟶ P :=
  PullbackCone.IsLimit.lift h (s.fst ≫ ι R) (s.snd ≫ ι S) (by
    have hs := congrArg (fun k : s.pt ⟶ D[A] ↦ k ≫ ι A) s.condition
    simpa only [Category.assoc, map_ι] using hs)

omit [RingObj P] [HasDisk[P]] [IsRingHom p] [IsRingHom q] in
private theorem pullbackCoordinate_fst (s : PullbackCone (map f) (map g)) :
    pullbackCoordinate w h s ≫ p = s.fst ≫ ι R :=
  PullbackCone.IsLimit.lift_fst h _ _ _

omit [RingObj P] [HasDisk[P]] [IsRingHom p] [IsRingHom q] in
private theorem pullbackCoordinate_snd (s : PullbackCone (map f) (map g)) :
    pullbackCoordinate w h s ≫ q = s.snd ≫ ι S :=
  PullbackCone.IsLimit.lift_snd h _ _ _

omit [HasDisk[P]] in
private theorem pullbackCoordinate_sq (s : PullbackCone (map f) (map g)) :
    pullbackCoordinate w h s * pullbackCoordinate w h s = 0 := by
  apply PullbackCone.IsLimit.hom_ext h
  · change (_ * _) ≫ p = 0 ≫ p
    rw [MonObj.mul_comp, pullbackCoordinate_fst, AddMonObj.zero_comp, comp_ι_mul_comp_ι]
  · change (_ * _) ≫ q = 0 ≫ q
    rw [MonObj.mul_comp, pullbackCoordinate_snd, AddMonObj.zero_comp, comp_ι_mul_comp_ι]

/-- A carrier pullback whose projections are ring morphisms gives a limiting disk cone. -/
@[no_expose]
def diskPullbackConeIsLimit : IsLimit (diskPullbackCone w) := by
  refine PullbackCone.IsLimit.mk _
    (fun s ↦ lift (pullbackCoordinate w h s) (pullbackCoordinate_sq w h s)) ?_ ?_ ?_
  · intro s
    apply firstOrderInfinitesimals.hom_ext
    simp only [Category.assoc, map_ι, lift_ι_assoc, pullbackCoordinate_fst]
  · intro s
    apply firstOrderInfinitesimals.hom_ext
    simp only [Category.assoc, map_ι, lift_ι_assoc, pullbackCoordinate_snd]
  · intro s m hm₁ hm₂
    apply firstOrderInfinitesimals.hom_ext
    apply PullbackCone.IsLimit.hom_ext h
    · change (m ≫ ι P) ≫ p = (_ ≫ ι P) ≫ p
      simpa only [Category.assoc, map_ι, lift_ι_assoc, pullbackCoordinate_fst] using
        congrArg (fun k : s.pt ⟶ D[R] ↦ k ≫ ι R) hm₁
    · change (m ≫ ι P) ≫ q = (_ ≫ ι P) ≫ q
      simpa only [Category.assoc, map_ι, lift_ι_assoc, pullbackCoordinate_snd] using
        congrArg (fun k : s.pt ⟶ D[S] ↦ k ≫ ι S) hm₂

section Comparison

variable [HasPullback (map f) (map g)]

/-- The canonical comparison from the disk of the pullback ring to the chosen disk pullback. -/
def diskPullbackIso : D[P] ≅ pullback (map f) (map g) :=
  (diskPullbackConeIsLimit w h).conePointUniqueUpToIso (limit.isLimit _)

/-- The forward comparison uses the native disk map of the left ring projection. -/
@[reassoc (attr := simp)]
theorem diskPullbackIso_hom_fst :
    (diskPullbackIso w h).hom ≫ pullback.fst (map f) (map g) = map p :=
  IsLimit.conePointUniqueUpToIso_hom_comp (diskPullbackConeIsLimit w h) (limit.isLimit _)
    WalkingCospan.left

/-- The forward comparison uses the native disk map of the right ring projection. -/
@[reassoc (attr := simp)]
theorem diskPullbackIso_hom_snd :
    (diskPullbackIso w h).hom ≫ pullback.snd (map f) (map g) = map q :=
  IsLimit.conePointUniqueUpToIso_hom_comp (diskPullbackConeIsLimit w h) (limit.isLimit _)
    WalkingCospan.right

/-- The left ring coordinate of the inverse is the left disk coordinate. -/
@[reassoc (attr := simp)]
theorem diskPullbackIso_inv_ι_fst : (diskPullbackIso w h).inv ≫ ι P ≫ p =
    pullback.fst (map f) (map g) ≫ ι R := by
  rw [← map_ι, ← Category.assoc]
  exact congrArg (fun k ↦ k ≫ ι R)
    (IsLimit.conePointUniqueUpToIso_inv_comp (diskPullbackConeIsLimit w h) (limit.isLimit _)
      WalkingCospan.left)

/-- The right ring coordinate of the inverse is the right disk coordinate. -/
@[reassoc (attr := simp)]
theorem diskPullbackIso_inv_ι_snd : (diskPullbackIso w h).inv ≫ ι P ≫ q =
    pullback.snd (map f) (map g) ≫ ι S := by
  rw [← map_ι, ← Category.assoc]
  exact congrArg (fun k ↦ k ≫ ι S)
    (IsLimit.conePointUniqueUpToIso_inv_comp (diskPullbackConeIsLimit w h) (limit.isLimit _)
      WalkingCospan.right)

end Comparison

end CategoryTheory.firstOrderInfinitesimals
