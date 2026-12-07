/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleRingMap
public import Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import all MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWidePullbackRing

/-!
# Base change of wide pullbacks of higher tuples

Each supplied binary carrier pullback gives a binary pullback of higher tuples, by the
wide ring comparison with two labels. Lifting into these binary tuple cones factor by
factor identifies the supplied changed wide limit with the pullback of the original
wide tuple limit. The base leg remains part of the construction with no factors.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory (toUnit)
open scoped CommRingObj

namespace CategoryTheory.higherInfinitesimalsTuple

universe u v w

local notation "HasTupleEqualizer[" R "," k "," n "]" =>
  HasEqualizer
    (PolynomialLocus.tupleMap R (Int.castRingHom (𝟙_ _ ⟶ R))
      (higherInfinitesimalEquations k n))
    (toUnit (∏ᶜ fun _ : Fin n ↦ R) ≫ PolynomialLocus.zeroPoint R (Fin (k + 1) → Fin n))

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  (k n : ℕ)

private abbrev pairRing (R S : CommRingObjCat C) : Bool → CommRingObjCat C
  | false => R
  | true => S

section Binary

variable {A R S P : CommRingObjCat C}
  (f : R ⟶ A) (g : S ⟶ A) (a : P ⟶ R) (d : P ⟶ S)
  (h : a.hom ≫ f.hom = d.hom ≫ g.hom)
  (hl : IsLimit (PullbackCone.mk a.hom d.hom h))
  [HasProduct (fun _ : Fin n ↦ A.X)] [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ A.X)]
  [HasTupleEqualizer[A.X,k,n]]
  [HasProduct (fun _ : Fin n ↦ R.X)] [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ R.X)]
  [HasTupleEqualizer[R.X,k,n]]
  [HasProduct (fun _ : Fin n ↦ S.X)] [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ S.X)]
  [HasTupleEqualizer[S.X,k,n]]
  [HasProduct (fun _ : Fin n ↦ P.X)] [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ P.X)]
  [HasTupleEqualizer[P.X,k,n]]

private abbrev pairArrows (f : R ⟶ A) (g : S ⟶ A) : ∀ j, pairRing R S j ⟶ A
  | false => f
  | true => g

private abbrev pairLegs (a : P ⟶ R) (d : P ⟶ S) : ∀ j, P ⟶ pairRing R S j
  | false => a
  | true => d

include h in
private theorem pairCondition (j : Bool) :
    (pairLegs a d j).hom ≫ (pairArrows f g j).hom = d.hom ≫ g.hom := by
  cases j
  · exact h
  · rfl

private def pairCarrierLimit :
    IsLimit (WidePullbackCone.mk (d.hom ≫ g.hom) (fun j ↦ (pairLegs a d j).hom)
      (pairCondition f g a d h)) := by
  let u (s : WidePullbackCone (fun j ↦ (pairArrows f g j).hom)) : s.pt ⟶ P.X :=
    PullbackCone.IsLimit.lift hl (s.π false) (s.π true)
      ((s.condition false).trans (s.condition true).symm)
  have uf (s : WidePullbackCone (fun j ↦ (pairArrows f g j).hom)) : u s ≫ a.hom = s.π false :=
    PullbackCone.IsLimit.lift_fst hl _ _ _
  have ug (s : WidePullbackCone (fun j ↦ (pairArrows f g j).hom)) : u s ≫ d.hom = s.π true :=
    PullbackCone.IsLimit.lift_snd hl _ _ _
  refine WidePullbackCone.IsLimit.mk _ u ?_ ?_ ?_
  · intro s
    change u s ≫ (d.hom ≫ g.hom) = s.base
    rw [← Category.assoc, ug]
    exact s.condition true
  · intro s j
    cases j
    · exact uf s
    · exact ug s
  · intro s m _ hm
    exact PullbackCone.IsLimit.hom_ext hl ((hm false).trans (uf s).symm)
      ((hm true).trans (ug s).symm)

include h in
private theorem tupleSquare : map k n a ≫ map k n f = map k n d ≫ map k n g := by
  rw [← map_comp, ← map_comp]
  exact congrArg (map k n) (CommRingObjCat.hom_ext h)

private def binaryTupleLimit :
    IsLimit (PullbackCone.mk (map k n a) (map k n d) (tupleSquare k n f g a d h)) := by
  letI : ∀ j, HasProduct (fun _ : Fin n ↦ (pairRing R S j).X) := by
    intro j
    cases j
    · exact (inferInstance : HasProduct (fun _ : Fin n ↦ R.X))
    · exact (inferInstance : HasProduct (fun _ : Fin n ↦ S.X))
  letI : ∀ j, HasProduct (fun _ : Fin (k + 1) → Fin n ↦ (pairRing R S j).X) := by
    intro j
    cases j
    · exact (inferInstance : HasProduct (fun _ : Fin (k + 1) → Fin n ↦ R.X))
    · exact (inferInstance : HasProduct (fun _ : Fin (k + 1) → Fin n ↦ S.X))
  letI : ∀ j, HasTupleEqualizer[(pairRing R S j).X,k,n] := by
    intro j
    cases j
    · exact (inferInstance : HasTupleEqualizer[R.X,k,n])
    · exact (inferInstance : HasTupleEqualizer[S.X,k,n])
  let wc := widePullbackRingIsLimit k n (pairArrows f g) (d ≫ g) (pairLegs a d)
    (pairCondition f g a d h) (pairCarrierLimit f g a d h hl)
  let plegs (t : PullbackCone (map k n f) (map k n g)) :
      ∀ j, t.pt ⟶ higherInfinitesimalsTuple (pairRing R S j).X k n
    | false => t.fst
    | true => t.snd
  let liftWide (t : PullbackCone (map k n f) (map k n g)) :=
    WidePullbackCone.IsLimit.lift wc (t.snd ≫ map k n g) (plegs t) (by
      intro j
      cases j
      · exact t.condition
      · rfl)
  have lf (t : PullbackCone (map k n f) (map k n g)) : liftWide t ≫ map k n a = t.fst :=
    WidePullbackCone.IsLimit.lift_π wc _ _ _ false
  have lg (t : PullbackCone (map k n f) (map k n g)) : liftWide t ≫ map k n d = t.snd :=
    WidePullbackCone.IsLimit.lift_π wc _ _ _ true
  refine PullbackCone.IsLimit.mk _ liftWide lf lg ?_
  intro t m hm hn
  apply WidePullbackCone.IsLimit.hom_ext wc
  · change m ≫ map k n (d ≫ g) = liftWide t ≫ map k n (d ≫ g)
    rw [map_comp k n d g]
    calc
      m ≫ map k n d ≫ map k n g = (m ≫ map k n d) ≫ map k n g := (Category.assoc _ _ _).symm
      _ = (liftWide t ≫ map k n d) ≫ map k n g :=
        congrArg (· ≫ map k n g) (hn.trans (lg t).symm)
      _ = liftWide t ≫ map k n d ≫ map k n g := Category.assoc _ _ _
  · intro j
    cases j
    · exact hm.trans (lf t).symm
    · exact hn.trans (lg t).symm

end Binary

section Comparison

variable {J : Type w} {A B : CommRingObjCat C} {R S : J → CommRingObjCat C}
  (f : ∀ j, R j ⟶ A) (g : B ⟶ A) (a : ∀ j, S j ⟶ R j) (d : ∀ j, S j ⟶ B)
  (h : ∀ j, (a j).hom ≫ (f j).hom = (d j).hom ≫ g.hom)
  (hl : ∀ j, IsLimit (PullbackCone.mk (a j).hom (d j).hom (h j)))
  [HasProduct (fun _ : Fin n ↦ A.X)] [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ A.X)]
  [HasTupleEqualizer[A.X,k,n]]
  [HasProduct (fun _ : Fin n ↦ B.X)] [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ B.X)]
  [HasTupleEqualizer[B.X,k,n]]
  [∀ i, HasProduct (fun _ : Fin n ↦ (R i).X)]
  [∀ i, HasProduct (fun _ : Fin (k + 1) → Fin n ↦ (R i).X)]
  [∀ i, HasTupleEqualizer[(R i).X,k,n]]
  [∀ i, HasProduct (fun _ : Fin n ↦ (S i).X)]
  [∀ i, HasProduct (fun _ : Fin (k + 1) → Fin n ↦ (S i).X)]
  [∀ i, HasTupleEqualizer[(S i).X,k,n]]
  (s : WidePullbackCone (fun j ↦ map k n (f j))) (hs : IsLimit s)
  (t : WidePullbackCone (fun j ↦ map k n (d j))) (ht : IsLimit t)

private def toOriginal : t.pt ⟶ s.pt :=
  WidePullbackCone.IsLimit.lift hs (t.base ≫ map k n g)
    (fun j ↦ t.π j ≫ map k n (a j)) (by
      intro j
      rw [Category.assoc, tupleSquare k n (f j) g (a j) (d j) (h j), ← Category.assoc,
        t.condition])

local notation "oldMap" => toOriginal k n f g a d h s hs t
private theorem toOriginal_π (j : J) : oldMap ≫ s.π j = t.π j ≫ map k n (a j) :=
  WidePullbackCone.IsLimit.lift_π hs _ _ _ j

private theorem toOriginal_base : oldMap ≫ s.base = t.base ≫ map k n g :=
  WidePullbackCone.IsLimit.lift_base hs _ _ _

private def pastedCone : PullbackCone s.base (map k n g) :=
  PullbackCone.mk oldMap t.base (toOriginal_base k n f g a d h s hs t)

private def pastedLimit : IsLimit (pastedCone k n f g a d h s hs t) := by
  let binary (j : J) := binaryTupleLimit k n (f j) g (a j) (d j) (h j) (hl j)
  let leg (p : PullbackCone s.base (map k n g)) (j : J) :=
    PullbackCone.IsLimit.lift (binary j) (p.fst ≫ s.π j) p.snd (by
      rw [Category.assoc, s.condition, p.condition])
  have la (p : PullbackCone s.base (map k n g)) (j : J) :
      leg p j ≫ map k n (a j) = p.fst ≫ s.π j :=
    PullbackCone.IsLimit.lift_fst (binary j) _ _ _
  have ld (p : PullbackCone s.base (map k n g)) (j : J) :
      leg p j ≫ map k n (d j) = p.snd := PullbackCone.IsLimit.lift_snd (binary j) _ _ _
  let u (p : PullbackCone s.base (map k n g)) :=
    WidePullbackCone.IsLimit.lift ht p.snd (leg p) (ld p)
  have ub (p : PullbackCone s.base (map k n g)) : u p ≫ t.base = p.snd :=
    WidePullbackCone.IsLimit.lift_base ht _ _ _
  have up (p : PullbackCone s.base (map k n g)) (j : J) : u p ≫ t.π j = leg p j :=
    WidePullbackCone.IsLimit.lift_π ht _ _ _ j
  change IsLimit (PullbackCone.mk oldMap t.base _)
  refine PullbackCone.IsLimit.mk _ u ?_ ub ?_
  · intro p
    apply WidePullbackCone.IsLimit.hom_ext hs
    · rw [Category.assoc, toOriginal_base, ← Category.assoc, ub, p.condition]
    · intro j
      rw [Category.assoc, toOriginal_π, ← Category.assoc, up, la]
  · intro p m hm hn
    apply WidePullbackCone.IsLimit.hom_ext ht (hn.trans (ub p).symm)
    intro j
    rw [up]
    apply PullbackCone.IsLimit.hom_ext (binary j)
    · change (m ≫ t.π j) ≫ map k n (a j) = leg p j ≫ map k n (a j)
      rw [la, Category.assoc, ← toOriginal_π k n f g a d h s hs t j, ← Category.assoc, hm]
    · change (m ≫ t.π j) ≫ map k n (d j) = leg p j ≫ map k n (d j)
      rw [ld, Category.assoc, t.condition, hn]

variable [HasPullback s.base (map k n g)]

/-- The changed wide tuple limit is the native pullback of the original wide tuple
limit along `map k n g`. Only the given binary carrier limits and tuple limits are used. -/
def widePullbackTupleBaseChangeIso : t.pt ≅ pullback s.base (map k n g) :=
  (pastedLimit k n f g a d h hl s hs t ht).conePointUniqueUpToIso (limit.isLimit _)

local notation "comparison" => widePullbackTupleBaseChangeIso k n f g a d h hl s hs t ht

/-- The comparison preserves the new base tuple, even for an empty family of factors. -/
theorem widePullbackTupleBaseChangeIso_hom_snd :
    (comparison).hom ≫ pullback.snd s.base (map k n g) = t.base :=
  IsLimit.conePointUniqueUpToIso_hom_comp (pastedLimit k n f g a d h hl s hs t ht)
    (limit.isLimit _) WalkingCospan.right

/-- The inverse recovers the original factor tuples under the supplied carrier projections. -/
theorem widePullbackTupleBaseChangeIso_inv_π (j : J) :
    (comparison).inv ≫ t.π j ≫ map k n (a j) = pullback.fst s.base (map k n g) ≫ s.π j := by
  have hfst : (comparison).inv ≫ oldMap = pullback.fst s.base (map k n g) :=
    IsLimit.conePointUniqueUpToIso_inv_comp (pastedLimit k n f g a d h hl s hs t ht)
      (limit.isLimit _) WalkingCospan.left
  rw [← toOriginal_π k n f g a d h s hs t j, ← Category.assoc, hfst]

/-- Over an empty factor family, the old base leg reads the original base-change map.
This equality in fact holds for any factor family. -/
theorem widePullbackTupleBaseChangeIso_hom_old_base :
    (comparison).hom ≫ pullback.fst s.base (map k n g) ≫ s.base = t.base ≫ map k n g := by
  rw [pullback.condition, ← Category.assoc, widePullbackTupleBaseChangeIso_hom_snd]

end Comparison

end CategoryTheory.higherInfinitesimalsTuple
