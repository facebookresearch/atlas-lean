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

/-!
# Fibers of incomplete wide higher-tuple covers

The selected overlaps determine the tuples on the factors that occur in the blocks.
An extension to the ambient cone chooses a tuple over the same base for each omitted factor.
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
  (base : T ⟶ higherInfinitesimalsTuple B.X k n) (points : ∀ a, T ⟶ (piece a).pt)
  (overBase : ∀ a, points a ≫ (piece a).base = base)

local notation "Omitted" => {i : I // ¬ ∃ a, i ∈ blocks a}
local notation "Tuple[" i "]" => higherInfinitesimalsTuple (CommRingObjCat.X (A i)) k n
private abbrev sparseExtensionChoices :=
  ∀ i : Omitted, {y : T ⟶ Tuple[i.val] // y ≫ map k n (f i.val) = base}

local notation "Choices" => sparseExtensionChoices f k n blocks base

private def sparseExtensionLeg (choices : Choices) (i : I) : T ⟶ Tuple[i] := by
  classical
  exact if h : ∃ a, i ∈ blocks a then
    points (Classical.choose h) ≫ (piece (Classical.choose h)).π ⟨i, Classical.choose_spec h⟩
  else (choices ⟨i, h⟩).val

private theorem sparseExtensionLeg_omitted (choices : Choices) (i : Omitted) :
    sparseExtensionLeg f k n blocks piece base points choices i.val = (choices i).val := by
  classical
  unfold sparseExtensionLeg
  rw [dite_eq_right i.property]

variable (s : WidePullbackCone (fun i ↦ map k n (f i))) (hs : IsLimit s)

private def sparseExtensionLift (choices : Choices) : T ⟶ s.pt :=
  WidePullbackCone.IsLimit.lift hs base (sparseExtensionLeg f k n blocks piece base points choices)
    (fun i ↦ by
      classical
      unfold sparseExtensionLeg
      split
      · rw [Category.assoc, WidePullbackCone.condition, overBase]
      · rename_i h
        exact (choices ⟨i, h⟩).property)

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
private theorem sparseExtensionLeg_in_block (choices : Choices) (a : K) (i : blocks a) :
    sparseExtensionLeg f k n blocks piece base points choices i.val = points a ≫ (piece a).π i := by
  classical
  unfold sparseExtensionLeg
  split
  · rename_i h
    let leg (b : {b : K // i.val ∈ blocks b}) := points b.val ≫ (piece b.val).π ⟨i.val, b.property⟩
    have chain : ∀ {b c : {b : K // i.val ∈ blocks b}},
        Relation.EqvGen (fun b c : {b : K // i.val ∈ blocks b} ↦ edges b.val c.val) b c →
          leg b = leg c := by
      intro b c path
      induction path with
      | rel b c e =>
        let j : (blocks b.val ∩ blocks c.val : Set I) := ⟨i.val, b.property, c.property⟩
        have he := congrArg (fun h : T ⟶ (overlap b.val c.val e).pt ↦
          h ≫ (overlap b.val c.val e).π j) (agree b.val c.val e)
        simpa only [leg, j, Category.assoc, widePullbackTupleFactorMap_π] using he
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    exact chain (connected i.val ⟨Classical.choose h, Classical.choose_spec h⟩ ⟨a, i.property⟩)
  · rename_i h
    exact (h ⟨a, i.property⟩).elim

variable (hp : ∀ a, IsLimit (piece a))

local notation "restrict(" a ")" =>
  widePullbackTupleFactorMap f (fun i : blocks a ↦ Subtype.val i) k n s (piece a) (hp a)

include overBase hs connected agree in
/-- The ambient points restricting to the prescribed block points and base are equivalent
to the family of fibers over that base on omitted factors. The forward map reads the
original ambient projections; the inverse is the native wide lift. Only selected-edge
overlap limits are used, and no omitted factor is assumed to have a preimage. -/
def widePullbackTupleSparseExtensionFiberEquiv :
    {z : T ⟶ s.pt // z ≫ s.base = base ∧ ∀ a, z ≫ restrict(a) = points a} ≃
      (∀ i : Omitted, {y : T ⟶ Tuple[i.val] // y ≫ map k n (f i.val) = base}) where
  toFun z i := ⟨z.val ≫ s.π i.val, by rw [Category.assoc, s.condition, z.property.1]⟩
  invFun choices := by
    let z := sparseExtensionLift f k n blocks piece base points overBase s hs choices
    refine ⟨z, WidePullbackCone.IsLimit.lift_base hs _ _ _, fun a ↦ ?_⟩
    apply WidePullbackCone.IsLimit.hom_ext (hp a)
    · rw [Category.assoc, widePullbackTupleFactorMap_base, overBase a]
      exact WidePullbackCone.IsLimit.lift_base hs _ _ _
    · intro i
      rw [Category.assoc, widePullbackTupleFactorMap_π]
      refine (WidePullbackCone.IsLimit.lift_π hs _ _ _ i.val).trans ?_
      exact sparseExtensionLeg_in_block f k n blocks piece base points edges overlap ho
        connected agree choices a i
  left_inv z := by
    apply Subtype.ext
    apply WidePullbackCone.IsLimit.hom_ext hs
    · exact (WidePullbackCone.IsLimit.lift_base hs _ _ _).trans z.property.1.symm
    · intro i
      refine (WidePullbackCone.IsLimit.lift_π hs _ _ _ i).trans ?_
      by_cases h : ∃ a, i ∈ blocks a
      · obtain ⟨a, ha⟩ := h
        let j : blocks a := ⟨i, ha⟩
        have he := congrArg (fun p : T ⟶ (piece a).pt ↦ p ≫ (piece a).π j) (z.property.2 a)
        rw [Category.assoc, widePullbackTupleFactorMap_π] at he
        exact (sparseExtensionLeg_in_block f k n blocks piece base points edges overlap ho
          connected agree _ a j).trans he.symm
      · exact sparseExtensionLeg_omitted f k n blocks piece base points _ ⟨i, h⟩
  right_inv choices := by
    funext i
    apply Subtype.ext
    exact (WidePullbackCone.IsLimit.lift_π hs _ _ _ i.val).trans
      (sparseExtensionLeg_omitted f k n blocks piece base points choices i)

end CategoryTheory.higherInfinitesimalsTuple
