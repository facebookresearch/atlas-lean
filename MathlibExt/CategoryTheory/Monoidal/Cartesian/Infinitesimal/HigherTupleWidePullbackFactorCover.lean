/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWidePullbackFactorSelection
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

/-!
# Gluing a cover of the factors of a wide higher-tuple pullback

A compatible pair of selections determines one common base leg and one leg at each factor.
On a shared factor, either selection gives the same leg. The wide tuple limit therefore
represents the pullback over the selected intersection, which still carries the base when
there are no shared factors.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory (toUnit)
open scoped CommRingObj

namespace CategoryTheory.higherInfinitesimalsTuple

universe u v w

private theorem factorCover {C : Type u} [Category.{v} C] {I : Type w}
    {B : C} {X : I → C} {f : ∀ i, X i ⟶ B} {L R : Set I}
    (cover : ∀ i : I, i ∈ L ∨ i ∈ R)
    {s : WidePullbackCone f} (hs : IsLimit s)
    {l : WidePullbackCone (fun i : L ↦ f i)} (hl : IsLimit l)
    {r : WidePullbackCone (fun i : R ↦ f i)} (hr : IsLimit r)
    {o : WidePullbackCone (fun i : (L ∩ R : Set I) ↦ f i)} (ho : IsLimit o)
    (sl : s.pt ⟶ l.pt) (sr : s.pt ⟶ r.pt) (lo : l.pt ⟶ o.pt) (ro : r.pt ⟶ o.pt)
    (slb : sl ≫ l.base = s.base) (srb : sr ≫ r.base = s.base)
    (lob : lo ≫ o.base = l.base) (rob : ro ≫ o.base = r.base)
    (slp : ∀ i : L, sl ≫ l.π i = s.π i) (srp : ∀ i : R, sr ≫ r.π i = s.π i)
    (lop : ∀ i : (L ∩ R : Set I), lo ≫ o.π i = l.π ⟨i, i.property.1⟩)
    (rop : ∀ i : (L ∩ R : Set I), ro ≫ o.π i = r.π ⟨i, i.property.2⟩) :
    IsPullback sl sr lo ro := by
  have w : sl ≫ lo = sr ≫ ro := by
    apply WidePullbackCone.IsLimit.hom_ext ho
    · simp only [Category.assoc, lob, rob, slb, srb]
    · intro i
      simp only [Category.assoc, lop, rop, slp, srp]
  refine IsPullback.of_isLimit (PullbackCone.isLimitAux' (PullbackCone.mk sl sr w) ?_)
  intro t
  have base_eq : t.fst ≫ l.base = t.snd ≫ r.base := by
    have h := congrArg (fun k ↦ k ≫ o.base) t.condition
    simpa only [Category.assoc, lob, rob] using h
  have overlap (i : I) (hi : i ∈ L) (hj : i ∈ R) :
      t.fst ≫ l.π ⟨i, hi⟩ = t.snd ≫ r.π ⟨i, hj⟩ := by
    have h := congrArg (fun k ↦ k ≫ o.π ⟨i, hi, hj⟩) t.condition
    simpa only [Category.assoc, lop, rop] using h
  classical
  let a (i : I) : t.pt ⟶ X i :=
    if hi : i ∈ L then t.fst ≫ l.π ⟨i, hi⟩
    else t.snd ≫ r.π ⟨i, (cover i).resolve_left hi⟩
  have a_left (i : L) : a i = t.fst ≫ l.π i := dite_eq_left i.property
  have a_right (i : R) : a i = t.snd ≫ r.π i := by
    by_cases hi : (i : I) ∈ L
    · exact (dite_eq_left hi).trans (overlap i hi i.property)
    · exact dite_eq_right hi
  have ha (i : I) : a i ≫ f i = t.fst ≫ l.base := by
    rcases cover i with hi | hi
    · rw [a_left ⟨i, hi⟩, Category.assoc, l.condition]
    · rw [a_right ⟨i, hi⟩, Category.assoc, r.condition, ← base_eq]
  let glued := WidePullbackCone.IsLimit.lift hs (t.fst ≫ l.base) a ha
  have gb : glued ≫ s.base = t.fst ≫ l.base :=
    WidePullbackCone.IsLimit.lift_base hs _ _ _
  have gp (i : I) : glued ≫ s.π i = a i := WidePullbackCone.IsLimit.lift_π hs _ _ _ i
  refine ⟨glued, ?_, ?_, ?_⟩
  · apply WidePullbackCone.IsLimit.hom_ext hl
    · simp only [PullbackCone.mk_fst, Category.assoc, slb, gb]
    · intro i
      simp only [PullbackCone.mk_fst, Category.assoc, slp, gp, a_left]
  · apply WidePullbackCone.IsLimit.hom_ext hr
    · simp only [PullbackCone.mk_snd, Category.assoc, srb, gb, base_eq]
    · intro i
      simp only [PullbackCone.mk_snd, Category.assoc, srp, gp, a_right]
  · intro m hm hn
    change m ≫ sl = t.fst at hm
    change m ≫ sr = t.snd at hn
    apply WidePullbackCone.IsLimit.hom_ext hs
    · rw [gb, ← slb, ← Category.assoc, hm]
    · intro i
      rw [gp]
      rcases cover i with hi | hi
      · rw [a_left ⟨i, hi⟩, ← slp ⟨i, hi⟩, ← Category.assoc, hm]
      · rw [a_right ⟨i, hi⟩, ← srp ⟨i, hi⟩, ← Category.assoc, hn]

local notation "HasTupleEqualizer[" R "," k "," n "]" =>
  HasEqualizer
    (PolynomialLocus.tupleMap R (Int.castRingHom (𝟙_ _ ⟶ R))
      (higherInfinitesimalEquations k n))
    (toUnit (∏ᶜ fun _ : Fin n ↦ R) ≫ PolynomialLocus.zeroPoint R (Fin (k + 1) → Fin n))

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {I : Type w} {B : CommRingObjCat C} {A : I → CommRingObjCat C}
  (f : ∀ i, A i ⟶ B) (k n : ℕ)
  [HasProduct (fun _ : Fin n ↦ B.X)] [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ B.X)]
  [HasTupleEqualizer[B.X,k,n]]
  [∀ i, HasProduct (fun _ : Fin n ↦ (A i).X)]
  [∀ i, HasProduct (fun _ : Fin (k + 1) → Fin n ↦ (A i).X)]
  [∀ i, HasTupleEqualizer[(A i).X,k,n]]

local notation "tupleArrows" => fun i ↦ map k n (f i)
local notation "select" => widePullbackTupleFactorMap

/-- The full wide higher-tuple limit is a pullback of the two covering selections over the
intersection selection, along the original factor-selection maps. Even an empty intersection
keeps the base tuple. Only the four displayed wide tuple limits are used. -/
theorem widePullbackTupleFactorCover_isPullback (L R : Set I)
    (cover : ∀ i : I, i ∈ L ∨ i ∈ R)
    (s : WidePullbackCone tupleArrows) (hs : IsLimit s)
    (l : WidePullbackCone (fun i : L ↦ tupleArrows i)) (hl : IsLimit l)
    (r : WidePullbackCone (fun i : R ↦ tupleArrows i)) (hr : IsLimit r)
    (o : WidePullbackCone (fun i : (L ∩ R : Set I) ↦ tupleArrows i)) (ho : IsLimit o) :
    IsPullback
      (select f (fun i : L ↦ (i : I)) k n s l hl)
      (select f (fun i : R ↦ (i : I)) k n s r hr)
      (select (fun i : L ↦ f i) (fun i : (L ∩ R : Set I) ↦ ⟨i, i.property.1⟩) k n l o ho)
      (select (fun i : R ↦ f i) (fun i : (L ∩ R : Set I) ↦ ⟨i, i.property.2⟩) k n r o ho) := by
  refine factorCover cover hs hl hr ho _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first
    | apply widePullbackTupleFactorMap_base
    | intro i; apply widePullbackTupleFactorMap_π

end CategoryTheory.higherInfinitesimalsTuple
