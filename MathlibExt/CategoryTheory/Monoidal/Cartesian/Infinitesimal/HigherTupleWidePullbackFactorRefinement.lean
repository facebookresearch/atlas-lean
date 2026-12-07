/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWidePullbackFactorFamily

/-! # Refinement of wide higher-tuple factor covers -/

public noncomputable section

open CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory (toUnit)
open scoped CommRingObj

namespace CategoryTheory.higherInfinitesimalsTuple

universe u v w x y

local notation "HasTupleEqualizer[" R "," k "," n "]" =>
  HasEqualizer
    (PolynomialLocus.tupleMap R (Int.castRingHom (𝟙_ _ ⟶ R))
      (higherInfinitesimalEquations k n))
    (toUnit (∏ᶜ fun _ : Fin n ↦ R) ≫ PolynomialLocus.zeroPoint R (Fin (k + 1) → Fin n))

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {I : Type w} {K : Type x} {J : Type y} {T : C} {B : CommRingObjCat C}
  {A : I → CommRingObjCat C} (f : ∀ i, A i ⟶ B) (k n : ℕ)
  [HasProduct (fun _ : Fin n ↦ B.X)] [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ B.X)]
  [HasTupleEqualizer[B.X,k,n]]
  [∀ i, HasProduct (fun _ : Fin n ↦ (A i).X)]
  [∀ i, HasProduct (fun _ : Fin (k + 1) → Fin n ↦ (A i).X)]
  [∀ i, HasTupleEqualizer[(A i).X,k,n]]
  (old : K → Set I)
  (piece : ∀ a, WidePullbackCone (fun i : old a ↦ map k n (f i)))
  (overlap : ∀ a b, WidePullbackCone (fun i : (old a ∩ old b : Set I) ↦ map k n (f i)))
  (ho : ∀ a b, IsLimit (overlap a b))

private theorem compatible_leg
    (z : WideTupleFactorFamilyData f k n old piece overlap ho T)
    (a b : K) (i : I) (ha : i ∈ old a) (hb : i ∈ old b) :
    z.point a ≫ (piece a).π ⟨i, ha⟩ = z.point b ≫ (piece b).π ⟨i, hb⟩ := by
  let j : (old a ∩ old b : Set I) := ⟨i, ha, hb⟩
  have h := congrArg (fun g : T ⟶ (overlap a b).pt ↦ g ≫ (overlap a b).π j)
    (z.point_overlap a b)
  simpa only [Category.assoc, widePullbackTupleFactorMap_π, j] using h

variable (fine : J → Set I) (parent : J → K) (sub : ∀ j, fine j ⊆ old (parent j))
  (finePiece : ∀ j, WidePullbackCone (fun i : fine j ↦ map k n (f i)))
  (fineOverlap : ∀ a b, WidePullbackCone (fun i : (fine a ∩ fine b : Set I) ↦ map k n (f i)))
  (hf : ∀ j, IsLimit (finePiece j)) (hfo : ∀ a b, IsLimit (fineOverlap a b))

local notation "OldData" => WideTupleFactorFamilyData f k n old piece overlap ho T
local notation "FineData" => WideTupleFactorFamilyData f k n fine finePiece fineOverlap hfo T
local notation "restriction(" j ")" => widePullbackTupleFactorMap
  (fun i : old (parent j) ↦ f i)
  (fun i : fine j ↦ Subtype.mk (Subtype.val i) (sub j (Subtype.property i)))
  k n (piece (parent j)) (finePiece j) (hf j)

/-- Restrict each point to the chosen subblock of its parent, retaining the common base.
The refined points agree on the original labels in each refined intersection. -/
def widePullbackTupleFactorFamilyRefine (z : OldData) : FineData where
  base := z.base
  point j := z.point (parent j) ≫ restriction(j)
  point_base j := by
    rw [Category.assoc, widePullbackTupleFactorMap_base, z.point_base]
  point_overlap a b := by
    apply WidePullbackCone.IsLimit.hom_ext (hfo a b)
    · simp only [Category.assoc, widePullbackTupleFactorMap_base, z.point_base]
    · intro i
      simp only [Category.assoc, widePullbackTupleFactorMap_π]
      exact compatible_leg f k n old piece overlap ho z (parent a) (parent b) i.val
        (sub a i.property.1) (sub b i.property.2)

private theorem glue_leg {L : Type*} (blocks : L → Set I)
    (p : ∀ a, WidePullbackCone (fun i : blocks a ↦ map k n (f i)))
    (o : ∀ a b, WidePullbackCone (fun i : (blocks a ∩ blocks b : Set I) ↦ map k n (f i)))
    (ol : ∀ a b, IsLimit (o a b)) (cover : ∀ i, ∃ a, i ∈ blocks a)
    (s : WidePullbackCone (fun i ↦ map k n (f i))) (hs : IsLimit s) (hl : ∀ a, IsLimit (p a))
    (z : WideTupleFactorFamilyData f k n blocks p o ol T) (a : L) (i : blocks a) :
    (widePullbackTupleFactorFamilyEquiv f k n blocks p o ol cover s hs hl).symm z ≫ s.π i.val =
      z.point a ≫ (p a).π i := by
  let e := widePullbackTupleFactorFamilyEquiv (T := T) f k n blocks p o ol cover s hs hl
  have h := congrArg (fun data : WideTupleFactorFamilyData f k n blocks p o ol T ↦
    data.point a ≫ (p a).π i) (e.apply_symm_apply z)
  change (e (e.symm z)).point a ≫ (p a).π i = _ at h
  rw [widePullbackTupleFactorFamilyEquiv_point, Category.assoc,
    widePullbackTupleFactorMap_π] at h
  exact h

/-- Gluing on the same total wide limit is unchanged by a covering refinement. -/
theorem widePullbackTupleFactorFamilyEquiv_refine
    (oldCover : ∀ i, ∃ a, i ∈ old a) (fineCover : ∀ i, ∃ j, i ∈ fine j)
    (s : WidePullbackCone (fun i ↦ map k n (f i))) (hs : IsLimit s)
    (hp : ∀ a, IsLimit (piece a)) (z : OldData) :
    (widePullbackTupleFactorFamilyEquiv f k n fine finePiece fineOverlap hfo
      fineCover s hs hf).symm
      (widePullbackTupleFactorFamilyRefine f k n old piece overlap ho fine parent sub
        finePiece fineOverlap hf hfo z) =
    (widePullbackTupleFactorFamilyEquiv f k n old piece overlap ho oldCover s hs hp).symm z := by
  apply WidePullbackCone.IsLimit.hom_ext hs
  · rw [widePullbackTupleFactorFamilyEquiv_symm_base, widePullbackTupleFactorFamilyEquiv_symm_base]
    rfl
  · intro i
    obtain ⟨j, hj⟩ := fineCover i
    rw [glue_leg f k n fine finePiece fineOverlap hfo fineCover s hs hf _ j ⟨i, hj⟩,
      glue_leg f k n old piece overlap ho oldCover s hs hp _ (parent j) ⟨i, sub j hj⟩]
    change (z.point (parent j) ≫ restriction(j)) ≫ (finePiece j).π ⟨i, hj⟩ = _
    rw [Category.assoc, widePullbackTupleFactorMap_π]

end CategoryTheory.higherInfinitesimalsTuple
