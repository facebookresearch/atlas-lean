/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWidePullbackFactorSelection
public import Mathlib.Logic.Relation

/-! # Gluing a wide higher-tuple cover using only its selected overlaps -/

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
  (base : T ⟶ higherInfinitesimalsTuple B.X k n) (points : ∀ a, T ⟶ (piece a).pt)
  (overBase : ∀ a, points a ≫ (piece a).base = base)
  (cover : ∀ i : I, ∃ a, i ∈ blocks a)

private def selectedCoverLeg (i : I) : T ⟶ higherInfinitesimalsTuple (A i).X k n :=
  points (Classical.choose (cover i)) ≫
    (piece (Classical.choose (cover i))).π ⟨i, Classical.choose_spec (cover i)⟩

variable (s : WidePullbackCone (fun i ↦ map k n (f i))) (hs : IsLimit s)

private def selectedCoverLift : T ⟶ s.pt :=
  WidePullbackCone.IsLimit.lift hs base (selectedCoverLeg f k n blocks piece points cover) (by
    intro i
    unfold selectedCoverLeg
    rw [Category.assoc, WidePullbackCone.condition, overBase])

variable (edges : K → K → Prop)
  (overlap : ∀ a b, edges a b →
    WidePullbackCone (fun i : (blocks a ∩ blocks b : Set I) ↦ map k n (f i)))
  (ho : ∀ a b (e : edges a b), IsLimit (overlap a b e))
  (connected : ∀ i : I, ∀ a b : {a : K // i ∈ blocks a},
    Relation.EqvGen (fun a b : {a : K // i ∈ blocks a} ↦ edges a.val b.val) a b)
  (agree : ∀ a b (e : edges a b),
    points a ≫ widePullbackTupleFactorMap (fun i : blocks a ↦ f i)
      (fun i : (blocks a ∩ blocks b : Set I) ↦ ⟨i.val, i.property.1⟩)
      k n (piece a) (overlap a b e) (ho a b e) =
    points b ≫ widePullbackTupleFactorMap (fun i : blocks b ↦ f i)
      (fun i : (blocks a ∩ blocks b : Set I) ↦ ⟨i.val, i.property.2⟩)
      k n (piece b) (overlap a b e) (ho a b e))

include connected agree in
private theorem selectedCoverLeg_eq (a : K) (i : blocks a) :
    selectedCoverLeg f k n blocks piece points cover i.val = points a ≫ (piece a).π i := by
  let leg (b : {b : K // i.val ∈ blocks b}) := points b.val ≫ (piece b.val).π ⟨i.val, b.property⟩
  have chain : ∀ {b c : {b : K // i.val ∈ blocks b}},
      Relation.EqvGen (fun b c : {b : K // i.val ∈ blocks b} ↦ edges b.val c.val) b c →
        leg b = leg c := by
    intro b c path
    induction path with
    | rel b c e =>
      let j : (blocks b.val ∩ blocks c.val : Set I) := ⟨i.val, b.property, c.property⟩
      have h := congrArg (fun h : T ⟶ (overlap b.val c.val e).pt ↦
        h ≫ (overlap b.val c.val e).π j) (agree b.val c.val e)
      simpa only [leg, j, Category.assoc, widePullbackTupleFactorMap_π] using h
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact chain (connected i.val ⟨Classical.choose (cover i.val), Classical.choose_spec (cover i.val)⟩
    ⟨a, i.property⟩)

variable (hp : ∀ a, IsLimit (piece a))

local notation "restrict(" a ")" =>
  widePullbackTupleFactorMap f (fun i : blocks a ↦ Subtype.val i) k n s (piece a) (hp a)

include overBase cover hs connected agree in
/-- A stage point of the total wide tuple limit is uniquely specified by covering block
points over the prescribed base that agree on the chosen edges. It suffices that the blocks
containing each factor are connected by those edges. No overlap object or limit is needed
for a pair of blocks that is not a chosen edge. -/
theorem existsUnique_widePullbackTuple_of_selectedOverlapLimits :
    ∃! z : T ⟶ s.pt, z ≫ s.base = base ∧ ∀ a, z ≫ restrict(a) = points a := by
  let z := selectedCoverLift f k n blocks piece base points overBase cover s hs
  refine ⟨z, ⟨WidePullbackCone.IsLimit.lift_base hs _ _ _, ?_⟩, ?_⟩
  · intro a
    apply WidePullbackCone.IsLimit.hom_ext (hp a)
    · rw [Category.assoc, widePullbackTupleFactorMap_base, overBase a]
      exact WidePullbackCone.IsLimit.lift_base hs _ _ _
    · intro i
      rw [Category.assoc, widePullbackTupleFactorMap_π]
      change selectedCoverLift f k n blocks piece base points overBase cover s hs ≫ s.π i.val = _
      rw [selectedCoverLift, WidePullbackCone.IsLimit.lift_π]
      exact selectedCoverLeg_eq f k n blocks piece points cover edges overlap ho connected agree a i
  · intro other h
    apply WidePullbackCone.IsLimit.hom_ext hs
    · exact h.1.trans (WidePullbackCone.IsLimit.lift_base hs _ _ _).symm
    · intro i
      let a := Classical.choose (cover i)
      let j : blocks a := ⟨i, Classical.choose_spec (cover i)⟩
      have hπ := congrArg (fun m : T ⟶ (piece a).pt ↦ m ≫ (piece a).π j) (h.2 a)
      simpa only [Category.assoc, widePullbackTupleFactorMap_π, z, selectedCoverLift,
        WidePullbackCone.IsLimit.lift_π, selectedCoverLeg, a, j] using hπ

end CategoryTheory.higherInfinitesimalsTuple
