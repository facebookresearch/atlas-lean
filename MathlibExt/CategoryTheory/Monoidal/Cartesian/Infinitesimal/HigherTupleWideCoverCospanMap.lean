/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWidePullbackFactorFamily

/-!
# Naturality of wide tuple cover restriction in the factor rings

A compatible morphism of ring cospans acts on stage points of the supplied wide tuple limits.
For a fixed cover, this action on the total point agrees with its action on the selected
points and on their common base. The base map need not be an identity.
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
  {I : Type w} {K : Type x} {T : C}
  {B B' : CommRingObjCat C} {A A' : I → CommRingObjCat C}
  {f : ∀ i, A i ⟶ B} {f' : ∀ i, A' i ⟶ B'} (k n : ℕ)
  [HasProduct (fun _ : Fin n ↦ B.X)] [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ B.X)]
  [HasTupleEqualizer[B.X,k,n]]
  [∀ i, HasProduct (fun _ : Fin n ↦ (A i).X)]
  [∀ i, HasProduct (fun _ : Fin (k + 1) → Fin n ↦ (A i).X)]
  [∀ i, HasTupleEqualizer[(A i).X,k,n]]
  [HasProduct (fun _ : Fin n ↦ B'.X)] [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ B'.X)]
  [HasTupleEqualizer[B'.X,k,n]]
  [∀ i, HasProduct (fun _ : Fin n ↦ (A' i).X)]
  [∀ i, HasProduct (fun _ : Fin (k + 1) → Fin n ↦ (A' i).X)]
  [∀ i, HasTupleEqualizer[(A' i).X,k,n]]

variable (b : B ⟶ B') (a : ∀ i, A i ⟶ A' i)
  (comm : ∀ i, a i ≫ f' i = f i ≫ b)

set_option quotPrecheck false in
local notation "movedCone(" choose "," s "," ht ")" =>
  WidePullbackCone.IsLimit.lift ht (WidePullbackCone.base s ≫ map k n b)
    (fun j ↦ WidePullbackCone.π s j ≫ map k n (a (choose j))) (by
      intro j
      rw [Category.assoc, ← map_comp]
      change _ ≫ map k n (a (choose j) ≫ f' (choose j)) = _
      rw [comm (choose j), map_comp, ← Category.assoc]
      exact congrArg (· ≫ map k n b) (WidePullbackCone.condition s j))

private theorem cospanMap_restrict {J L : Type*} (choose : J → I) (sub : L → J)
    (s : WidePullbackCone (fun j ↦ map k n (f (choose j))))
    (t : WidePullbackCone (fun j ↦ map k n (f' (choose j)))) (ht : IsLimit t)
    (s' : WidePullbackCone (fun l ↦ map k n (f (choose (sub l))))) (hs' : IsLimit s')
    (t' : WidePullbackCone (fun l ↦ map k n (f' (choose (sub l))))) (ht' : IsLimit t') :
    movedCone(choose,s,ht) ≫
        widePullbackTupleFactorMap (fun j ↦ f' (choose j)) sub k n t t' ht' =
      widePullbackTupleFactorMap (fun j ↦ f (choose j)) sub k n s s' hs' ≫
        movedCone(choose ∘ sub,s',ht') := by
  apply WidePullbackCone.IsLimit.hom_ext ht'
  · simp [Category.assoc, widePullbackTupleFactorMap_base, widePullbackTupleFactorMap_base_assoc]
  · intro l
    simp [Category.assoc, widePullbackTupleFactorMap_π, widePullbackTupleFactorMap_π_assoc]

variable (blocks : K → Set I)
  (s : ∀ j, WidePullbackCone (fun i : blocks j ↦ map k n (f i)))
  (t : ∀ j, WidePullbackCone (fun i : blocks j ↦ map k n (f' i)))
  (overlap : ∀ i j, WidePullbackCone (fun l : (blocks i ∩ blocks j : Set I) ↦ map k n (f l)))
  (overlap' : ∀ i j, WidePullbackCone (fun l : (blocks i ∩ blocks j : Set I) ↦ map k n (f' l)))
  (ho : ∀ i j, IsLimit (overlap i j)) (ho' : ∀ i j, IsLimit (overlap' i j))
  (ht : ∀ j, IsLimit (t j))

local notation "left(" i "," j ")" =>
  (fun l : (blocks i ∩ blocks j : Set I) ↦
    Subtype.mk (Subtype.val l) (And.left (Subtype.property l)))
local notation "right(" i "," j ")" =>
  (fun l : (blocks i ∩ blocks j : Set I) ↦
    Subtype.mk (Subtype.val l) (And.right (Subtype.property l)))

/-- Transport the common base and the selected points of the original compatible family along
commuting maps of the factor rings. This construction does not require the family to cover. -/
@[expose]
def widePullbackTupleFactorFamilyMap
    (z : WideTupleFactorFamilyData f k n blocks s overlap ho T) :
    WideTupleFactorFamilyData f' k n blocks t overlap' ho' T where
  base := z.base ≫ map k n b
  point j := z.point j ≫ movedCone((fun i : blocks j ↦ i.val), s j, ht j)
  point_base j := by
    have h : movedCone((fun i : blocks j ↦ i.val), s j, ht j) ≫
        (t j).base = (s j).base ≫ map k n b :=
      WidePullbackCone.IsLimit.lift_base (ht j) _ _ _
    rw [Category.assoc, h, ← Category.assoc, z.point_base]
  point_overlap i j := by
    let m := movedCone((fun l : (blocks i ∩ blocks j : Set I) ↦ l.val), overlap i j, ho' i j)
    have hl := cospanMap_restrict k n b a comm (fun l : blocks i ↦ l.val) (left(i,j))
      (s i) (t i) (ht i) (overlap i j) (ho i j) (overlap' i j) (ho' i j)
    have hr := cospanMap_restrict k n b a comm (fun l : blocks j ↦ l.val) (right(i,j))
      (s j) (t j) (ht j) (overlap i j) (ho i j) (overlap' i j) (ho' i j)
    simp only [Category.assoc, hl, hr]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ m) (z.point_overlap i j)).trans (Category.assoc _ _ _))

/-- The original forward cover comparison commutes with a morphism of the factor-ring
cospans. This compares the actual maps on the total, selected, and overlap limits. -/
theorem widePullbackTupleFactorFamilyEquiv_cospanMap
    (cover : ∀ i : I, ∃ j, i ∈ blocks j)
    (u : WidePullbackCone (fun i ↦ map k n (f i))) (hu : IsLimit u)
    (u' : WidePullbackCone (fun i ↦ map k n (f' i))) (hu' : IsLimit u')
    (hs : ∀ j, IsLimit (s j)) (z : T ⟶ u.pt) :
    widePullbackTupleFactorFamilyEquiv f' k n blocks t overlap' ho' cover u' hu' ht
        (z ≫ movedCone(id,u,hu')) =
      widePullbackTupleFactorFamilyMap k n b a comm blocks s t overlap overlap' ho ho' ht
        (widePullbackTupleFactorFamilyEquiv f k n blocks s overlap ho cover u hu hs z) := by
  let es := widePullbackTupleFactorFamilyEquiv f k n blocks s overlap ho cover u hu hs (T := T)
  let et := widePullbackTupleFactorFamilyEquiv f' k n blocks t overlap' ho' cover u' hu' ht (T := T)
  have hSource (x : T ⟶ u.pt) : (es x).base = x ≫ u.base := by
    have h := widePullbackTupleFactorFamilyEquiv_symm_base f k n blocks s overlap ho
      cover u hu hs (es x)
    change es.symm (es x) ≫ u.base = _ at h
    rw [Equiv.symm_apply_apply] at h
    exact h.symm
  have hTarget (x : T ⟶ u'.pt) : (et x).base = x ≫ u'.base := by
    have h := widePullbackTupleFactorFamilyEquiv_symm_base f' k n blocks t overlap' ho'
      cover u' hu' ht (et x)
    change et.symm (et x) ≫ u'.base = _ at h
    rw [Equiv.symm_apply_apply] at h
    exact h.symm
  apply WideTupleFactorFamilyData.ext
  · change (et (z ≫ movedCone(id,u,hu'))).base =
      (es z).base ≫ map k n b
    rw [hSource, hTarget]
    simp [Category.assoc]
  · funext j
    rw [widePullbackTupleFactorFamilyEquiv_point]
    change (z ≫ movedCone(id,u,hu')) ≫
          widePullbackTupleFactorMap f' (fun i : blocks j ↦ i.val) k n u' (t j) (ht j) =
      (widePullbackTupleFactorFamilyEquiv f k n blocks s overlap ho cover u hu hs z).point j ≫ _
    rw [widePullbackTupleFactorFamilyEquiv_point, Category.assoc, Category.assoc]
    exact congrArg (z ≫ ·)
      (cospanMap_restrict k n b a comm id (fun i : blocks j ↦ i.val)
        u u' hu' (s j) (hs j) (t j) (ht j))

end CategoryTheory.higherInfinitesimalsTuple
