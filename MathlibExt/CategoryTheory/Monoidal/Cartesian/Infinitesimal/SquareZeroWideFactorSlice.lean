/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroWideFactorFamily
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# The slice equalizer of a square-zero disk factor cover

In the slice over the base disk, the full wide limit is the equalizer of the two
restrictions from the product of the block limits to the product of the ordered
pairwise intersection limits. The product cones used here need only exist in the slice.
-/

@[expose] public noncomputable section

open CategoryTheory Limits
open scoped RingObj AddMonObj

namespace CategoryTheory.firstOrderInfinitesimals

universe u v w z

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {I : Type w} {K : Type z} {B : C} {R : I → C} [RingObj B] [∀ i, RingObj (R i)]
  (f : ∀ i, R i ⟶ B) [∀ i, IsRingHom (f i)]
  [HasEqualizer (𝟙 B * 𝟙 B) (0 : B ⟶ B)]
  [∀ i, HasEqualizer (𝟙 (R i) * 𝟙 (R i)) (0 : R i ⟶ R i)]
  (blocks : K → Set I)

local notation "D" => firstOrderInfinitesimals
local notation "full" => (fun i : I ↦ map (f i))
local notation "leg[" U "]" => (fun i : U ↦ map (f (Subtype.val i)))
local notation "res[" a "," b "," e "]" =>
  WidePullback.lift (arrows := b) (WidePullback.base a)
    (fun i ↦ WidePullback.π a (e i)) (fun i ↦ WidePullback.π_arrow a (e i))
local notation "inLeft[" U "," V "]" => Set.inclusion (Set.inter_subset_left (s := U) (t := V))
local notation "inRight[" U "," V "]" => Set.inclusion (Set.inter_subset_right (s := U) (t := V))

variable
  [hBlock : ∀ a : K, HasWidePullback (firstOrderInfinitesimals B)
    (fun i : blocks a ↦ firstOrderInfinitesimals (R i.val)) (fun i : blocks a ↦ map (f i.val))]
  [hOverlap : ∀ a b : K, HasWidePullback (firstOrderInfinitesimals B)
    (fun i : (blocks a ∩ blocks b : Set I) ↦ firstOrderInfinitesimals (R i.val))
    (fun i : (blocks a ∩ blocks b : Set I) ↦ map (f i.val))]

local notation "Pieces" =>
  (fun a : K ↦ Over.mk (WidePullback.base leg[blocks a]))
local notation "Overlaps" =>
  (fun pair : K × K ↦ Over.mk (WidePullback.base
    leg[(blocks (_root_.Prod.fst pair) ∩ blocks (_root_.Prod.snd pair) : Set I)]))
local notation "leftLeg[" U "," V "]" =>
  res[leg[U], leg[(U ∩ V : Set I)], inLeft[U, V]]
local notation "rightLeg[" U "," V "]" =>
  res[leg[V], leg[(U ∩ V : Set I)], inRight[U, V]]
local notation "fromLeft[" a "," b "]" =>
  Over.homMk (leftLeg[blocks a, blocks b]) (WidePullback.lift_base _ _ _ _)
local notation "fromRight[" a "," b "]" =>
  Over.homMk (rightLeg[blocks a, blocks b]) (WidePullback.lift_base _ _ _ _)

variable [blockProduct : HasProduct (fun a : K ↦
    Over.mk (WidePullback.base (fun i : blocks a ↦ map (f i.val))))]
  [overlapProduct : HasProduct (fun pair : K × K ↦ Over.mk (WidePullback.base
    (fun i : (blocks pair.1 ∩ blocks pair.2 : Set I) ↦ map (f i.val))))]

/-- The two ordered-pair restriction arrows between the chosen slice products. -/
def diskWideSliceOverlapMaps : (∏ᶜ Pieces ⟶ ∏ᶜ Overlaps) × (∏ᶜ Pieces ⟶ ∏ᶜ Overlaps) :=
  (Pi.lift fun pair ↦ Pi.π Pieces pair.1 ≫ fromLeft[(pair.1), (pair.2)],
    Pi.lift fun pair ↦ Pi.π Pieces pair.2 ≫ fromRight[(pair.1), (pair.2)])

variable [hFull : HasWidePullback (firstOrderInfinitesimals B)
  (fun i : I ↦ firstOrderInfinitesimals (R i)) (fun i : I ↦ map (f i))]

local notation "Full" => Over.mk (WidePullback.base full)
local notation "wholeTo[" a "]" =>
  Over.homMk (res[full, leg[blocks a], (Subtype.val : blocks a → I)])
    (WidePullback.lift_base _ _ _ _)

/-- The original full wide disk limit gives a fork by its actual block selections. -/
def diskWideSliceFork : Fork (diskWideSliceOverlapMaps f blocks).1
    (diskWideSliceOverlapMaps f blocks).2 := by
  let restrict : Full ⟶ ∏ᶜ Pieces := Pi.lift (fun a ↦ wholeTo[a])
  refine Fork.ofι restrict (Pi.hom_ext _ _ fun pair ↦ ?_)
  simp only [diskWideSliceOverlapMaps, Category.assoc, Pi.lift_comp_π,
    Pi.lift_comp_π_assoc, restrict]
  apply Over.OverMorphism.ext
  apply WidePullback.hom_ext leg[(blocks pair.1 ∩ blocks pair.2 : Set I)]
  · intro i
    simp only [Over.comp_left, Over.homMk_left, Category.assoc, WidePullback.lift_π]
  · simp only [Over.comp_left, Over.homMk_left, Category.assoc, WidePullback.lift_base]

variable (cover : ∀ i : I, ∃ a : K, i ∈ blocks a)

/-- The full disk fork is limiting in the slice, by generalized-point descent. -/
@[no_expose] def diskWideSliceIsLimit : IsLimit (diskWideSliceFork f blocks) := by
  refine Fork.IsLimit.mk' _ (fun cone ↦ ?_)
  let localPoint (a : K) := cone.ι ≫ Pi.π Pieces a
  let datum : DiskWideFactorFamilyData f blocks cone.pt.left := {
    base := cone.pt.hom
    point := fun a ↦ (localPoint a).left
    overBase := fun a ↦ Over.w (localPoint a)
    overlap := fun a b ↦ by
      have same := congrArg (fun m ↦ (m ≫ Pi.π Overlaps (a, b)).left) cone.condition
      simpa only [diskWideSliceOverlapMaps, Category.assoc, Pi.lift_comp_π, localPoint,
        Over.comp_left, Over.homMk_left] using same }
  let equiv := diskWideFactorFamilyEquiv (T := cone.pt.left) f blocks cover
  let glued : cone.pt ⟶ Full := Over.homMk (equiv.symm datum)
    (diskWideFactorFamilyEquiv_symm_base f blocks cover datum)
  refine ⟨glued, ?_, ?_⟩
  · apply Pi.hom_ext
    intro a
    change (glued ≫ Pi.lift (fun a ↦ wholeTo[a])) ≫ Pi.π Pieces a = _
    simp only [Category.assoc, Pi.lift_comp_π]
    apply Over.OverMorphism.ext
    change equiv.symm datum ≫ res[full, leg[blocks a], (Subtype.val : blocks a → I)] =
      datum.point a
    exact (diskWideFactorFamilyEquiv_point f blocks cover (equiv.symm datum) a).symm.trans
      (congrArg (fun d : DiskWideFactorFamilyData f blocks cone.pt.left ↦ d.point a)
        (equiv.apply_symm_apply datum))
  · intro other hother
    change other ≫ Pi.lift (fun a ↦ wholeTo[a]) = cone.ι at hother
    apply Over.OverMorphism.ext
    apply WidePullback.hom_ext full
    · intro i
      obtain ⟨a, ha⟩ := cover i
      let j : blocks a := ⟨i, ha⟩
      have h := congrArg (fun m ↦ (m ≫ Pi.π Pieces a).left ≫ WidePullback.π leg[blocks a] j)
        hother
      have g := congrArg (fun d : DiskWideFactorFamilyData f blocks cone.pt.left ↦
        d.point a ≫ WidePullback.π leg[blocks a] j) (equiv.apply_symm_apply datum)
      change (diskWideFactorFamilyEquiv f blocks cover (equiv.symm datum)).point a ≫ _ = _ at g
      rw [diskWideFactorFamilyEquiv_point] at g
      simp only [Category.assoc, Pi.lift_comp_π] at h
      change (other.left ≫ res[full, leg[blocks a], (Subtype.val : blocks a → I)]) ≫
        WidePullback.π leg[blocks a] j = datum.point a ≫ WidePullback.π leg[blocks a] j at h
      have native : res[full, leg[blocks a], (Subtype.val : blocks a → I)] ≫
          WidePullback.π leg[blocks a] j = WidePullback.π full i :=
        WidePullback.lift_π _ _ _ _ j
      simp only [Category.assoc, WidePullback.lift_π] at g
      exact (congrArg (fun m ↦ other.left ≫ m) native).symm.trans
        ((Category.assoc _ _ _).symm.trans (h.trans g.symm))
    · exact (Over.w other).trans (Over.w glued).symm

/-- An empty covering family makes the full wide disk limit terminal in the slice,
not necessarily terminal in the ambient category. -/
@[no_expose] def diskWideSliceIsTerminalOfEmpty [IsEmpty K] : IsTerminal Full := by
  have noFactor (i : I) : False := by
    obtain ⟨a, _⟩ := cover i
    exact isEmptyElim a
  refine IsTerminal.ofUniqueHom (fun stage ↦ ?_) ?_
  · let lift := WidePullback.lift (arrows := full) stage.hom
      (fun i ↦ (noFactor i).elim) (fun i ↦ (noFactor i).elim)
    exact Over.homMk lift (WidePullback.lift_base _ _ _ _)
  · intro stage hom
    apply Over.OverMorphism.ext
    apply WidePullback.hom_ext full
    · intro i
      exact (noFactor i).elim
    · exact (Over.w _).trans (Over.w _).symm

end CategoryTheory.firstOrderInfinitesimals
