/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWidePullbackFactorSelection

/-!
# Descent for a family of selections of a wide higher-tuple pullback

A stage point of the total wide tuple limit determines a base tuple and a point of each
selected limit. The selected points agree under the two native restrictions to each pairwise
intersection. Conversely, a covering family of such selections, with a common base tuple,
determines one stage point. The base tuple is still part of the data for an empty cover.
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
  {I : Type w} {K : Type x} {T : C} {B : CommRingObjCat C} {A : I → CommRingObjCat C}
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

local notation "baseTuple" => higherInfinitesimalsTuple B.X k n

local notation "leftMap(" a "," b ")" => widePullbackTupleFactorMap (fun i : blocks a ↦ f i)
  (fun i : (blocks a ∩ blocks b : Set I) ↦
    Subtype.mk (Subtype.val i) (And.left (Subtype.property i)))
    k n (piece a) (overlap a b) (ho a b)
local notation "rightMap(" a "," b ")" => widePullbackTupleFactorMap (fun i : blocks b ↦ f i)
  (fun i : (blocks a ∩ blocks b : Set I) ↦
    Subtype.mk (Subtype.val i) (And.right (Subtype.property i)))
    k n (piece b) (overlap a b) (ho a b)

/-- Compatible selected stage points, with one explicitly supplied common base tuple. -/
@[ext]
structure WideTupleFactorFamilyData (T : C) where
  base : T ⟶ baseTuple
  point : ∀ a, T ⟶ (piece a).pt
  point_base : ∀ a, point a ≫ (piece a).base = base
  point_overlap : ∀ a b, point a ≫ leftMap(a,b) = point b ≫ rightMap(a,b)

variable (cover : ∀ i : I, ∃ a, i ∈ blocks a)
  (s : WidePullbackCone (fun i ↦ map k n (f i))) (hs : IsLimit s)
  (hp : ∀ a, IsLimit (piece a))

local notation "Data" => WideTupleFactorFamilyData f k n blocks piece overlap ho T
local notation "select(" a ")" =>
  widePullbackTupleFactorMap f (fun i : blocks a ↦ Subtype.val i) k n s (piece a) (hp a)

private def restrictFamily (z : T ⟶ s.pt) : Data where
  base := z ≫ s.base
  point a := z ≫ select(a)
  point_base a := by
    rw [Category.assoc, widePullbackTupleFactorMap_base]
  point_overlap a b := by
    apply WidePullbackCone.IsLimit.hom_ext (ho a b)
    · simp only [Category.assoc, widePullbackTupleFactorMap_base]
    · intro i
      simp only [Category.assoc, widePullbackTupleFactorMap_π]

private def chosenLeg (z : Data) (i : I) : T ⟶ higherInfinitesimalsTuple (A i).X k n :=
  z.point (Classical.choose (cover i)) ≫
    (piece (Classical.choose (cover i))).π ⟨i, Classical.choose_spec (cover i)⟩

private theorem chosenLeg_eq (z : Data) (a : K) (i : blocks a) :
    chosenLeg f k n blocks piece overlap ho cover z i = z.point a ≫ (piece a).π i := by
  let b := Classical.choose (cover (i : I))
  let j : (blocks b ∩ blocks a : Set I) := ⟨i, Classical.choose_spec (cover (i : I)), i.property⟩
  have h := congrArg (fun m : T ⟶ (overlap b a).pt ↦ m ≫ (overlap b a).π j)
    (z.point_overlap b a)
  simpa only [Category.assoc, widePullbackTupleFactorMap_π, j, b, chosenLeg] using h

private def glueFamily (z : Data) : T ⟶ s.pt :=
  WidePullbackCone.IsLimit.lift hs z.base (chosenLeg f k n blocks piece overlap ho cover z) (by
    intro i
    obtain ⟨a, ha⟩ := cover i
    rw [chosenLeg_eq f k n blocks piece overlap ho cover z a ⟨i, ha⟩,
      Category.assoc, (piece a).condition, z.point_base])

/-- Stage points of the supplied total wide tuple limit are equivalent to compatible
points of all the supplied selected limits together with their common base tuple. -/
def widePullbackTupleFactorFamilyEquiv : (T ⟶ s.pt) ≃ Data where
  toFun := restrictFamily f k n blocks piece overlap ho s hp
  invFun := glueFamily f k n blocks piece overlap ho cover s hs
  left_inv z := by
    apply WidePullbackCone.IsLimit.hom_ext hs
    · exact WidePullbackCone.IsLimit.lift_base hs _ _ _
    · intro i
      obtain ⟨a, ha⟩ := cover i
      rw [glueFamily, WidePullbackCone.IsLimit.lift_π,
        chosenLeg_eq f k n blocks piece overlap ho cover _ a ⟨i, ha⟩]
      change (z ≫ select(a)) ≫ (piece a).π ⟨i, ha⟩ = _
      rw [Category.assoc, widePullbackTupleFactorMap_π]
  right_inv z := by
    apply WideTupleFactorFamilyData.ext
    · exact WidePullbackCone.IsLimit.lift_base hs _ _ _
    · funext a
      apply WidePullbackCone.IsLimit.hom_ext (hp a)
      · change (glueFamily f k n blocks piece overlap ho cover s hs z ≫ select(a)) ≫
          (piece a).base = _
        rw [Category.assoc, widePullbackTupleFactorMap_base, glueFamily,
          WidePullbackCone.IsLimit.lift_base, z.point_base]
      · intro i
        change (glueFamily f k n blocks piece overlap ho cover s hs z ≫ select(a)) ≫
          (piece a).π i = _
        rw [Category.assoc, widePullbackTupleFactorMap_π, glueFamily,
          WidePullbackCone.IsLimit.lift_π, chosenLeg_eq]

/-- The forward equivalence uses the original selection maps, without changing the labels. -/
theorem widePullbackTupleFactorFamilyEquiv_point (z : T ⟶ s.pt) (a : K) :
    (widePullbackTupleFactorFamilyEquiv f k n blocks piece overlap ho cover s hs hp z).point a =
      z ≫ select(a) := by
  unfold widePullbackTupleFactorFamilyEquiv
  rfl

/-- The inverse retains the supplied base, in particular when the cover and factor type
are both empty. -/
theorem widePullbackTupleFactorFamilyEquiv_symm_base (z : Data) :
    (widePullbackTupleFactorFamilyEquiv f k n blocks piece overlap ho cover s hs hp).symm z ≫
      s.base = z.base := by
  change glueFamily f k n blocks piece overlap ho cover s hs z ≫ s.base = z.base
  exact WidePullbackCone.IsLimit.lift_base hs _ _ _

end CategoryTheory.higherInfinitesimalsTuple
