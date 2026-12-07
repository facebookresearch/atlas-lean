/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWidePullbackFactorFamily
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

/-!
# The factor-cover equalizer in the slice over the base tuple

The two maps from the product of the selected cones to the product of their pairwise
intersections are formed in the slice over the base tuple. The full wide tuple cone,
with its original base leg, is their equalizer. With no blocks it is terminal in the slice.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory (toUnit)
open scoped CommRingObj

namespace CategoryTheory.higherInfinitesimalsTuple

universe u v w x

local notation "HasTupleEqualizer[" R "," k "," n "]" =>
  HasEqualizer
    (PolynomialLocus.tupleMap R (Int.castRingHom (𝟙_ _ ⟶ R))
      (higherInfinitesimalEquations k n))
    (toUnit (∏ᶜ fun _ : Fin n ↦ R) ≫ PolynomialLocus.zeroPoint R (Fin (k + 1) → Fin n))

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {I : Type w} {K : Type x} {B : CommRingObjCat C} {A : I → CommRingObjCat C}
  (f : ∀ i, A i ⟶ B) (k n : ℕ)
  [HasProduct (fun _ : Fin n ↦ B.X)] [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ B.X)]
  [HasTupleEqualizer[B.X,k,n]]
  [∀ i, HasProduct (fun _ : Fin n ↦ (A i).X)]
  [∀ i, HasProduct (fun _ : Fin (k + 1) → Fin n ↦ (A i).X)]
  [∀ i, HasTupleEqualizer[(A i).X,k,n]]
  (blocks : K → Set I)
  (piece : ∀ a, WidePullbackCone (fun i : blocks a ↦ map k n (f i)))
  (overlap : ∀ a b, WidePullbackCone (fun i : (blocks a ∩ blocks b : Set I) ↦ map k n (f i)))
  (ho : ∀ a b, IsLimit (overlap a b))
  (s : WidePullbackCone (fun i ↦ map k n (f i))) (hs : IsLimit s)
  (hp : ∀ a, IsLimit (piece a))
  (cover : ∀ i : I, ∃ a, i ∈ blocks a)

local notation "Pieces" => (fun a ↦ Over.mk (WidePullbackCone.base (piece a)))
local notation "Intersections" =>
  (fun ab : K × K ↦
    Over.mk (WidePullbackCone.base (overlap (_root_.Prod.fst ab) (_root_.Prod.snd ab))))
local notation "stageEquiv" => widePullbackTupleFactorFamilyEquiv f k n blocks piece overlap ho
  cover s hs hp

private def restrictPiece (a : K) : Over.mk s.base ⟶ Pieces a :=
  Over.homMk (widePullbackTupleFactorMap f (fun i : blocks a ↦ i.val) k n s (piece a) (hp a))
    (widePullbackTupleFactorMap_base _ _ _ _ _ _ _)

private def restrictLeft (a b : K) : Pieces a ⟶ Intersections (a, b) :=
  Over.homMk (widePullbackTupleFactorMap (fun i : blocks a ↦ f i)
    (fun i : (blocks a ∩ blocks b : Set I) ↦ ⟨i.val, i.property.1⟩)
    k n (piece a) (overlap a b) (ho a b))
    (widePullbackTupleFactorMap_base _ _ _ _ _ _ _)

private def restrictRight (a b : K) : Pieces b ⟶ Intersections (a, b) :=
  Over.homMk (widePullbackTupleFactorMap (fun i : blocks b ↦ f i)
    (fun i : (blocks a ∩ blocks b : Set I) ↦ ⟨i.val, i.property.2⟩)
    k n (piece b) (overlap a b) (ho a b))
    (widePullbackTupleFactorMap_base _ _ _ _ _ _ _)

variable [HasProduct (fun a ↦ Over.mk (WidePullbackCone.base (piece a)))]
  [HasProduct (fun ab : K × K ↦ Over.mk (WidePullbackCone.base (overlap ab.1 ab.2)))]

/-- The two actual pairwise restriction maps between the chosen products in the slice. -/
def wideTupleFactorSliceMaps : (∏ᶜ Pieces ⟶ ∏ᶜ Intersections) ×
    (∏ᶜ Pieces ⟶ ∏ᶜ Intersections) :=
  (Pi.lift fun ab ↦ Pi.π Pieces ab.1 ≫ restrictLeft f k n blocks piece overlap ho ab.1 ab.2,
   Pi.lift fun ab ↦ Pi.π Pieces ab.2 ≫ restrictRight f k n blocks piece overlap ho ab.1 ab.2)

local notation "firstMap" =>
  _root_.Prod.fst (wideTupleFactorSliceMaps f k n blocks piece overlap ho)
local notation "secondMap" =>
  _root_.Prod.snd (wideTupleFactorSliceMaps f k n blocks piece overlap ho)

/-- The full wide tuple cone as an object over the base, with its original selections. -/
def wideTupleFactorSliceFork : Fork firstMap secondMap := by
  refine Fork.ofι (Pi.lift (restrictPiece f k n blocks piece s hp)) ?_
  apply Pi.hom_ext
  rintro ⟨a, b⟩
  simp only [wideTupleFactorSliceMaps, Category.assoc, Pi.lift_comp_π_assoc, Pi.lift_comp_π]
  apply Over.OverMorphism.ext
  apply WidePullbackCone.IsLimit.hom_ext (ho a b)
  · simp only [Over.comp_left, restrictPiece, restrictLeft, restrictRight, Over.homMk_left,
      Category.assoc, widePullbackTupleFactorMap_base]
  · intro i
    simp only [Over.comp_left, restrictPiece, restrictLeft, restrictRight, Over.homMk_left,
      Category.assoc, widePullbackTupleFactorMap_π]

local notation "fullFork" => wideTupleFactorSliceFork f k n blocks piece overlap ho s hp

private def forkFamily (z : Fork firstMap secondMap) :
    WideTupleFactorFamilyData f k n blocks piece overlap ho z.pt.left where
  base := z.pt.hom
  point a := (z.ι ≫ Pi.π Pieces a).left
  point_base a := Over.w _
  point_overlap a b := by
    have h := congrArg (fun m ↦ (m ≫ Pi.π Intersections (a, b)).left) z.condition
    simpa only [wideTupleFactorSliceMaps, Category.assoc, Pi.lift_comp_π, Over.comp_left,
      restrictLeft, restrictRight, Over.homMk_left] using h

private def forkLift (z : Fork firstMap secondMap) : z.pt ⟶ (fullFork).pt :=
  Over.homMk ((stageEquiv).symm (forkFamily f k n blocks piece overlap ho z))
    (widePullbackTupleFactorFamilyEquiv_symm_base f k n blocks piece overlap ho cover s hs hp _)

/-- The full wide tuple fork is an equalizer in the slice over the actual tuple base. -/
def wideTupleFactorSliceIsLimit : IsLimit fullFork := by
  have fac (z : Fork firstMap secondMap) :
      forkLift f k n blocks piece overlap ho s hs hp cover z ≫ (fullFork).ι = z.ι := by
    apply Pi.hom_ext
    intro a
    let u : z.pt ⟶ Over.mk s.base := forkLift f k n blocks piece overlap ho s hs hp cover z
    change (u ≫ Pi.lift (restrictPiece f k n blocks piece s hp)) ≫ Pi.π Pieces a = _
    rw [Category.assoc, Pi.lift_comp_π]
    apply Over.OverMorphism.ext
    change ((stageEquiv).symm (forkFamily f k n blocks piece overlap ho z)) ≫
      widePullbackTupleFactorMap f (fun i : blocks a ↦ i.val) k n s (piece a) (hp a) = _
    rw [← widePullbackTupleFactorFamilyEquiv_point f k n blocks piece overlap ho cover s hs hp,
      Equiv.apply_symm_apply]
    rfl
  refine Fork.IsLimit.mk _ (forkLift f k n blocks piece overlap ho s hs hp cover) fac ?_
  intro z m hm
  change z.pt ⟶ Over.mk s.base at m
  change m ≫ Pi.lift (restrictPiece f k n blocks piece s hp) = z.ι at hm
  apply Over.OverMorphism.ext
  change m.left = (stageEquiv).symm (forkFamily f k n blocks piece overlap ho z)
  apply (stageEquiv).injective
  rw [Equiv.apply_symm_apply]
  apply WideTupleFactorFamilyData.ext
  · have hb := widePullbackTupleFactorFamilyEquiv_symm_base f k n blocks piece overlap ho
      cover s hs hp (stageEquiv m.left)
    rw [Equiv.symm_apply_apply] at hb
    exact hb.symm.trans (Over.w m)
  · funext a
    rw [widePullbackTupleFactorFamilyEquiv_point]
    have h := congrArg (fun m ↦ (m ≫ Pi.π Pieces a).left) hm
    simpa only [Category.assoc, Pi.lift_comp_π, Over.comp_left, restrictPiece,
      Over.homMk_left, forkFamily] using h

omit [HasProduct (fun a ↦ Over.mk (WidePullbackCone.base (piece a)))]
  [HasProduct (fun ab : K × K ↦ Over.mk (WidePullbackCone.base (overlap ab.1 ab.2)))] in
/-- An empty covering family leaves the full tuple limit terminal over its base. -/
def wideTupleFactorSliceIsTerminalOfEmpty [IsEmpty K] : IsTerminal (Over.mk s.base) := by
  let h (z : Over (higherInfinitesimalsTuple B.X k n)) :
      WideTupleFactorFamilyData f k n blocks piece overlap ho z.left :=
    ⟨z.hom, isEmptyElim, fun i ↦ isEmptyElim i, fun i ↦ isEmptyElim i⟩
  refine IsTerminal.ofUniqueHom (fun z ↦ Over.homMk ((stageEquiv).symm (h z))
    (widePullbackTupleFactorFamilyEquiv_symm_base f k n blocks piece overlap ho cover s hs hp _)) ?_
  intro z m
  apply Over.OverMorphism.ext
  change m.left = (stageEquiv).symm (h z)
  apply (stageEquiv).injective
  rw [Equiv.apply_symm_apply]
  apply WideTupleFactorFamilyData.ext
  · have hb := widePullbackTupleFactorFamilyEquiv_symm_base f k n blocks piece overlap ho
      cover s hs hp (stageEquiv m.left)
    rw [Equiv.symm_apply_apply] at hb
    exact hb.symm.trans (Over.w m)
  · funext i
    exact isEmptyElim i

end CategoryTheory.higherInfinitesimalsTuple
