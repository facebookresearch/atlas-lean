/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWidePullbackBaseChange
import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWidePullbackBaseChange

/-!
# Maps of factors in wide base change of higher tuples

With the two bases and the base-change map fixed, each map over the old base induces a
map of the changed binary tuple factors. The resulting wide maps commute with the
base-change comparison, using the identity on the new base in the binary pullback map.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory (toUnit)
open scoped CommRingObj

namespace CategoryTheory.higherInfinitesimalsTuple

universe u v w

local notation "HasTuple[" R "," k "," n "]" =>
  HasEqualizer
    (PolynomialLocus.tupleMap R (Int.castRingHom (𝟙_ _ ⟶ R))
      (higherInfinitesimalEquations k n))
    (toUnit (∏ᶜ fun _ : Fin n ↦ R) ≫ PolynomialLocus.zeroPoint R (Fin (k + 1) → Fin n))

section WideMap

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {J : Type w} {A : CommRingObjCat C} {R R' : J → CommRingObjCat C} (k n : ℕ)
  [HasProduct (fun _ : Fin n ↦ A.X)] [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ A.X)]
  [HasTuple[A.X,k,n]]
  [∀ j, HasProduct (fun _ : Fin n ↦ (R j).X)]
  [∀ j, HasProduct (fun _ : Fin (k + 1) → Fin n ↦ (R j).X)] [∀ j, HasTuple[(R j).X,k,n]]
  [∀ j, HasProduct (fun _ : Fin n ↦ (R' j).X)]
  [∀ j, HasProduct (fun _ : Fin (k + 1) → Fin n ↦ (R' j).X)] [∀ j, HasTuple[(R' j).X,k,n]]
  {f : ∀ j, R j ⟶ A} {f' : ∀ j, R' j ⟶ A}
  (s : WidePullbackCone (fun j ↦ map k n (f j)))
  (s' : WidePullbackCone (fun j ↦ map k n (f' j))) (hs' : IsLimit s')
  (p : ∀ j, higherInfinitesimalsTuple (R j).X k n ⟶ higherInfinitesimalsTuple (R' j).X k n)
  (hp : ∀ j, p j ≫ map k n (f' j) = map k n (f j))

/-- Map the supplied wide tuple cone over the same base using the given factor arrows.
Only the target wide cone needs to be limiting. -/
@[expose] def wideTupleMapOverBase : s.pt ⟶ s'.pt :=
  WidePullbackCone.IsLimit.lift hs' s.base (fun j ↦ s.π j ≫ p j) (fun j ↦ by
    rw [Category.assoc, hp j, s.condition])

/-- The induced wide map fixes the common base projection. -/
@[reassoc] theorem wideTupleMapOverBase_base :
    wideTupleMapOverBase k n s s' hs' p hp ≫ s'.base = s.base :=
  WidePullbackCone.IsLimit.lift_base hs' _ _ _

/-- The induced wide map acts at each projection by the supplied factor arrow. -/
@[reassoc] theorem wideTupleMapOverBase_π (j : J) :
    wideTupleMapOverBase k n s s' hs' p hp ≫ s'.π j = s.π j ≫ p j :=
  WidePullbackCone.IsLimit.lift_π hs' _ _ _ j

end WideMap

section Binary

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {A B R R' S S' : CommRingObjCat C} (k n : ℕ)
  [HasProduct (fun _ : Fin n ↦ A.X)] [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ A.X)]
  [HasTuple[A.X,k,n]]
  [HasProduct (fun _ : Fin n ↦ B.X)] [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ B.X)]
  [HasTuple[B.X,k,n]]
  [HasProduct (fun _ : Fin n ↦ R.X)] [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ R.X)]
  [HasTuple[R.X,k,n]]
  [HasProduct (fun _ : Fin n ↦ R'.X)] [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ R'.X)]
  [HasTuple[R'.X,k,n]]
  [HasProduct (fun _ : Fin n ↦ S.X)] [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ S.X)]
  [HasTuple[S.X,k,n]]
  [HasProduct (fun _ : Fin n ↦ S'.X)] [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ S'.X)]
  [HasTuple[S'.X,k,n]]
  {f : R ⟶ A} (f' : R' ⟶ A) (g : B ⟶ A) (a : S ⟶ R) (d : S ⟶ B)
  (a' : S' ⟶ R') (d' : S' ⟶ B)
  (h : a.hom ≫ f.hom = d.hom ≫ g.hom)
  (h' : a'.hom ≫ f'.hom = d'.hom ≫ g.hom)
  (hl' : IsLimit (PullbackCone.mk a'.hom d'.hom h'))
  (p : R ⟶ R') (hp : p ≫ f' = f)

/-- The native binary limit induces the factor map on the specified changed tuple loci:
compose the old projection with the factor map and leave the new projection unchanged. -/
def baseChangedTupleFactorMap : higherInfinitesimalsTuple S.X k n ⟶
    higherInfinitesimalsTuple S'.X k n :=
  PullbackCone.IsLimit.lift (binaryTupleLimit k n f' g a' d' h' hl')
    (map k n a ≫ map k n p) (map k n d) (by
      rw [Category.assoc, ← map_comp, hp]
      exact tupleSquare k n f g a d h)

/-- The first projection of the changed factor map is the old projection followed by the
original factor map on tuples. -/
@[reassoc] theorem baseChangedTupleFactorMap_fst :
    baseChangedTupleFactorMap k n f' g a d a' d' h h' hl' p hp ≫ map k n a' =
      map k n a ≫ map k n p :=
  PullbackCone.IsLimit.lift_fst (binaryTupleLimit k n f' g a' d' h' hl') _ _ _

/-- The second projection of the changed factor map is the original new-base projection. -/
@[reassoc] theorem baseChangedTupleFactorMap_snd :
    baseChangedTupleFactorMap k n f' g a d a' d' h h' hl' p hp ≫ map k n d' = map k n d :=
  PullbackCone.IsLimit.lift_snd (binaryTupleLimit k n f' g a' d' h' hl') _ _ _

end Binary

section Comparison

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {J : Type w} {A B : CommRingObjCat C} {R R' S S' : J → CommRingObjCat C} (k n : ℕ)
  [HasProduct (fun _ : Fin n ↦ A.X)] [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ A.X)]
  [HasTuple[A.X,k,n]]
  [HasProduct (fun _ : Fin n ↦ B.X)] [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ B.X)]
  [HasTuple[B.X,k,n]]
  [∀ j, HasProduct (fun _ : Fin n ↦ (R j).X)]
  [∀ j, HasProduct (fun _ : Fin (k + 1) → Fin n ↦ (R j).X)] [∀ j, HasTuple[(R j).X,k,n]]
  [∀ j, HasProduct (fun _ : Fin n ↦ (R' j).X)]
  [∀ j, HasProduct (fun _ : Fin (k + 1) → Fin n ↦ (R' j).X)] [∀ j, HasTuple[(R' j).X,k,n]]
  [∀ j, HasProduct (fun _ : Fin n ↦ (S j).X)]
  [∀ j, HasProduct (fun _ : Fin (k + 1) → Fin n ↦ (S j).X)] [∀ j, HasTuple[(S j).X,k,n]]
  [∀ j, HasProduct (fun _ : Fin n ↦ (S' j).X)]
  [∀ j, HasProduct (fun _ : Fin (k + 1) → Fin n ↦ (S' j).X)] [∀ j, HasTuple[(S' j).X,k,n]]
  (f : ∀ j, R j ⟶ A) (f' : ∀ j, R' j ⟶ A) (g : B ⟶ A)
  (a : ∀ j, S j ⟶ R j) (d : ∀ j, S j ⟶ B) (a' : ∀ j, S' j ⟶ R' j) (d' : ∀ j, S' j ⟶ B)
  (h : ∀ j, (a j).hom ≫ (f j).hom = (d j).hom ≫ g.hom)
  (h' : ∀ j, (a' j).hom ≫ (f' j).hom = (d' j).hom ≫ g.hom)
  (hl : ∀ j, IsLimit (PullbackCone.mk (a j).hom (d j).hom (h j)))
  (hl' : ∀ j, IsLimit (PullbackCone.mk (a' j).hom (d' j).hom (h' j)))
  (p : ∀ j, R j ⟶ R' j) (hp : ∀ j, p j ≫ f' j = f j)
  (s : WidePullbackCone (fun j ↦ map k n (f j))) (hs : IsLimit s)
  (s' : WidePullbackCone (fun j ↦ map k n (f' j))) (hs' : IsLimit s')
  (t : WidePullbackCone (fun j ↦ map k n (d j))) (ht : IsLimit t)
  (t' : WidePullbackCone (fun j ↦ map k n (d' j))) (ht' : IsLimit t')
  [HasPullback s.base (map k n g)] [HasPullback s'.base (map k n g)]

local notation "oldMap" => wideTupleMapOverBase k n s s' hs' (fun j ↦ map k n (p j))
  (fun j ↦ Eq.trans (Eq.symm (map_comp k n (p j) (f' j))) (congrArg (map k n) (hp j)))
local notation "q" => fun j ↦ baseChangedTupleFactorMap k n (f' j) g
  (a j) (d j) (a' j) (d' j) (h j) (h' j) (hl' j) (p j) (hp j)
local notation "newMap" => wideTupleMapOverBase k n t t' ht' q
  (fun j ↦ baseChangedTupleFactorMap_snd k n (f' j) g
    (a j) (d j) (a' j) (d' j) (h j) (h' j) (hl' j) (p j) (hp j))
local notation "compIso" => widePullbackTupleBaseChangeIso k n f g a d h hl s hs t ht
local notation "compIso'" => widePullbackTupleBaseChangeIso k n f' g a' d' h' hl' s' hs' t' ht'
local notation "pbMap" => pullback.map s.base (map k n g) s'.base (map k n g)
  oldMap (𝟙 _) (𝟙 _)
    (Eq.trans (Category.comp_id _)
      (Eq.symm (wideTupleMapOverBase_base k n s s' hs' (fun j ↦ map k n (p j)) _)))
    (Eq.trans (Category.comp_id _) (Eq.symm (Category.id_comp _)))

/-- The forward arrows of the given wide base-change comparisons intertwine the native maps
on the original and changed factors over fixed bases. The map on the binary pullbacks uses
the original wide map and the identity on each base. -/
theorem widePullbackTupleBaseChangeIso_factor_naturality :
    newMap ≫ (compIso').hom = (compIso).hom ≫ pbMap := by
  have fst : (compIso).hom ≫ pullback.fst s.base (map k n g) =
      toOriginal k n f g a d h s hs t :=
    (limit.isLimit _).fac (pastedCone k n f g a d h s hs t) WalkingCospan.left
  have fst' : (compIso').hom ≫ pullback.fst s'.base (map k n g) =
      toOriginal k n f' g a' d' h' s' hs' t' :=
    (limit.isLimit _).fac (pastedCone k n f' g a' d' h' s' hs' t') WalkingCospan.left
  have snd := widePullbackTupleBaseChangeIso_hom_snd k n f g a d h hl s hs t ht
  have snd' := widePullbackTupleBaseChangeIso_hom_snd k n f' g a' d' h' hl' s' hs' t' ht'
  apply pullback.hom_ext
  · apply WidePullbackCone.IsLimit.hom_ext hs'
    · simp only [Category.assoc, pullback.lift_fst_assoc, reassoc_of% fst, reassoc_of% fst',
        wideTupleMapOverBase_base, toOriginal_base, wideTupleMapOverBase_base_assoc]
    · intro j
      have hj := toOriginal_π k n f g a d h s hs t j
      have hj' := toOriginal_π k n f' g a' d' h' s' hs' t' j
      simp only [Category.assoc, pullback.lift_fst_assoc, reassoc_of% fst, reassoc_of% fst',
        wideTupleMapOverBase_π, hj', wideTupleMapOverBase_π_assoc,
        reassoc_of% hj, baseChangedTupleFactorMap_fst]
  · simp only [Category.assoc, pullback.lift_snd, Category.comp_id, snd, snd',
      wideTupleMapOverBase_base]

end Comparison

end CategoryTheory.higherInfinitesimalsTuple
