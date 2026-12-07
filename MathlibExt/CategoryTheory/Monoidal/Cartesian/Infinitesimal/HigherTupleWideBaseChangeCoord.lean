/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWidePullbackBaseChange

/-!
# Coordinate selection and wide higher-tuple base change

Coordinate selection at each factor and at the base induces maps of the supplied wide
limits. The base-change comparison intertwines these maps with the map of the binary
pullbacks, also retaining the base component when there are no factors.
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

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {J : Type w} {A : CommRingObjCat C} {R : J → CommRingObjCat C}
  (k n m : ℕ)
  [HasProduct (fun _ : Fin n ↦ A.X)] [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ A.X)]
  [HasTuple[A.X,k,n]]
  [HasProduct (fun _ : Fin m ↦ A.X)] [HasProduct (fun _ : Fin (k + 1) → Fin m ↦ A.X)]
  [HasTuple[A.X,k,m]]
  [∀ j, HasProduct (fun _ : Fin n ↦ (R j).X)]
  [∀ j, HasProduct (fun _ : Fin (k + 1) → Fin n ↦ (R j).X)] [∀ j, HasTuple[(R j).X,k,n]]
  [∀ j, HasProduct (fun _ : Fin m ↦ (R j).X)]
  [∀ j, HasProduct (fun _ : Fin (k + 1) → Fin m ↦ (R j).X)] [∀ j, HasTuple[(R j).X,k,m]]
  (f : ∀ j, R j ⟶ A) (labels : Fin m → Fin n)
  (s : WidePullbackCone (fun j ↦ map k n (f j)))
  (s' : WidePullbackCone (fun j ↦ map k m (f j))) (hs' : IsLimit s')

/-- The induced map between wide tuple cones selects the same coordinates on every leg,
including the base leg. Only the target cone needs to be limiting. -/
def widePullbackTupleCoordMap : s.pt ⟶ s'.pt :=
  WidePullbackCone.IsLimit.lift hs' (s.base ≫ select A.X k labels)
    (fun j ↦ s.π j ≫ select (R j).X k labels) (fun j ↦ by
      rw [Category.assoc, ← map_select k n (f j) labels, ← Category.assoc, s.condition])

/-- The base leg of the wide coordinate map selects from the original base tuple. -/
@[reassoc]
theorem widePullbackTupleCoordMap_base :
    widePullbackTupleCoordMap k n m f labels s s' hs' ≫ s'.base =
      s.base ≫ select A.X k labels := WidePullbackCone.IsLimit.lift_base hs' _ _ _

/-- Each factor leg of the wide coordinate map selects from that original factor tuple. -/
@[reassoc]
theorem widePullbackTupleCoordMap_π (j : J) :
    widePullbackTupleCoordMap k n m f labels s s' hs' ≫ s'.π j =
      s.π j ≫ select (R j).X k labels := WidePullbackCone.IsLimit.lift_π hs' _ _ _ j

section BaseChange

variable {B : CommRingObjCat C} {S : J → CommRingObjCat C}
  (g : B ⟶ A) (a : ∀ j, S j ⟶ R j) (d : ∀ j, S j ⟶ B)
  (h : ∀ j, (a j).hom ≫ (f j).hom = (d j).hom ≫ g.hom)
  (hl : ∀ j, IsLimit (PullbackCone.mk (a j).hom (d j).hom (h j)))
  [HasProduct (fun _ : Fin n ↦ B.X)] [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ B.X)]
  [HasTuple[B.X,k,n]]
  [HasProduct (fun _ : Fin m ↦ B.X)] [HasProduct (fun _ : Fin (k + 1) → Fin m ↦ B.X)]
  [HasTuple[B.X,k,m]]
  [∀ j, HasProduct (fun _ : Fin n ↦ (S j).X)]
  [∀ j, HasProduct (fun _ : Fin (k + 1) → Fin n ↦ (S j).X)] [∀ j, HasTuple[(S j).X,k,n]]
  [∀ j, HasProduct (fun _ : Fin m ↦ (S j).X)]
  [∀ j, HasProduct (fun _ : Fin (k + 1) → Fin m ↦ (S j).X)] [∀ j, HasTuple[(S j).X,k,m]]
  (hs : IsLimit s)
  (t : WidePullbackCone (fun j ↦ map k n (d j))) (ht : IsLimit t)
  (t' : WidePullbackCone (fun j ↦ map k m (d j))) (ht' : IsLimit t')
  [HasPullback s.base (map k n g)] [HasPullback s'.base (map k m g)]

local notation "oldSelect" => widePullbackTupleCoordMap k n m f labels s s' hs'
local notation "newSelect" => widePullbackTupleCoordMap k n m d labels t t' ht'
local notation "cn" => widePullbackTupleBaseChangeIso k n f g a d h hl s hs t ht
local notation "cm" => widePullbackTupleBaseChangeIso k m f g a d h hl s' hs' t' ht'
local notation "pbSelect" =>
  pullback.map s.base (map k n g) s'.base (map k m g) oldSelect
    (select B.X k labels) (select A.X k labels)
    (Eq.symm (widePullbackTupleCoordMap_base k n m f labels s s' hs')) (map_select k n g labels)

omit [CartesianMonoidalCategory C] [BraidedCategory C] in
private theorem hom_of_inv_read {X Y Z : C} (e : X ≅ Y) {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : e.inv ≫ f = g) : e.hom ≫ g = f := by
  rw [← h, ← Category.assoc, e.hom_inv_id, Category.id_comp]

/-- The forward arrows of the actual wide base-change comparisons commute with coordinate
selection. The map between the pullbacks is `pullback.map` on the wide and base selectors. -/
theorem widePullbackTupleBaseChangeIso_coord_naturality :
    newSelect ≫ (cm).hom = (cn).hom ≫ pbSelect := by
  have faceN (j : J) : (cn).hom ≫ pullback.fst s.base (map k n g) ≫ s.π j =
      t.π j ≫ map k n (a j) :=
    hom_of_inv_read cn (widePullbackTupleBaseChangeIso_inv_π k n f g a d h hl s hs t ht j)
  have faceM (j : J) : (cm).hom ≫ pullback.fst s'.base (map k m g) ≫ s'.π j =
      t'.π j ≫ map k m (a j) :=
    hom_of_inv_read cm (widePullbackTupleBaseChangeIso_inv_π k m f g a d h hl s' hs' t' ht' j)
  have baseN := widePullbackTupleBaseChangeIso_hom_old_base k n f g a d h hl s hs t ht
  have baseM := widePullbackTupleBaseChangeIso_hom_old_base k m f g a d h hl s' hs' t' ht'
  have sndN := widePullbackTupleBaseChangeIso_hom_snd k n f g a d h hl s hs t ht
  have sndM := widePullbackTupleBaseChangeIso_hom_snd k m f g a d h hl s' hs' t' ht'
  apply pullback.hom_ext
  · apply WidePullbackCone.IsLimit.hom_ext hs'
    · simp only [Category.assoc, pullback.lift_fst_assoc, widePullbackTupleCoordMap_base,
        baseM, reassoc_of% baseN, widePullbackTupleCoordMap_base_assoc, map_select k n g]
    · intro j
      simp only [Category.assoc, pullback.lift_fst_assoc, faceM,
        widePullbackTupleCoordMap_π, widePullbackTupleCoordMap_π_assoc,
        reassoc_of% (faceN j), map_select k n (a j)]
  · simp only [Category.assoc, pullback.lift_snd, sndM, reassoc_of% sndN,
      widePullbackTupleCoordMap_base]

end BaseChange

end CategoryTheory.higherInfinitesimalsTuple
