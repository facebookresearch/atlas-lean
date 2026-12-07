/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWidePullbackFactorFamily
public import Mathlib.Logic.Relation

/-! # Descent along sparse overlaps of wide higher-tuple factor covers -/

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

local notation "leftMap(" a "," b ")" => widePullbackTupleFactorMap (fun i : blocks a ↦ f i)
  (fun i : (blocks a ∩ blocks b : Set I) ↦
    Subtype.mk (Subtype.val i) (And.left (Subtype.property i)))
    k n (piece a) (overlap a b) (ho a b)
local notation "rightMap(" a "," b ")" => widePullbackTupleFactorMap (fun i : blocks b ↦ f i)
  (fun i : (blocks a ∩ blocks b : Set I) ↦
    Subtype.mk (Subtype.val i) (And.right (Subtype.property i)))
    k n (piece b) (overlap a b) (ho a b)

variable (edges : K → K → Prop)
  (connected : ∀ i : I, ∀ a b : {a : K // i ∈ blocks a},
    Relation.EqvGen (fun a b : {a : K // i ∈ blocks a} ↦ edges a.val b.val) a b)
  (base : T ⟶ higherInfinitesimalsTuple B.X k n) (points : ∀ a, T ⟶ (piece a).pt)
  (overBase : ∀ a, points a ≫ (piece a).base = base)
  (agree : ∀ a b, edges a b →
    points a ≫ widePullbackTupleFactorMap (fun i : blocks a ↦ f i)
      (fun i : (blocks a ∩ blocks b : Set I) ↦ ⟨i.val, i.property.1⟩)
      k n (piece a) (overlap a b) (ho a b) =
    points b ≫ widePullbackTupleFactorMap (fun i : blocks b ↦ f i)
      (fun i : (blocks a ∩ blocks b : Set I) ↦ ⟨i.val, i.property.2⟩)
      k n (piece b) (overlap a b) (ho a b))

include connected overBase agree in
/-- With a common base, agreement on selected overlaps implies agreement on every overlap
when each factor's subgraph of containing blocks is connected. The edge relation need not
itself be symmetric. -/
theorem widePullbackTupleFactorOverlap_of_connected (a b : K) :
    points a ≫ leftMap(a,b) = points b ≫ rightMap(a,b) := by
  apply WidePullbackCone.IsLimit.hom_ext (ho a b)
  · simp only [Category.assoc, widePullbackTupleFactorMap_base, overBase]
  · intro i
    simp only [Category.assoc, widePullbackTupleFactorMap_π]
    let label := i.val
    let leg (c : {c : K // label ∈ blocks c}) : T ⟶ higherInfinitesimalsTuple (A label).X k n :=
      points c.val ≫ (piece c.val).π ⟨label, c.property⟩
    have chain : ∀ {c d : {c : K // label ∈ blocks c}},
        Relation.EqvGen (fun c d : {c : K // label ∈ blocks c} ↦ edges c.val d.val) c d →
          leg c = leg d := by
      intro c d path
      induction path with
      | rel c d hc =>
        let j : (blocks c.val ∩ blocks d.val : Set I) := ⟨label, c.property, d.property⟩
        have he := congrArg (fun g : T ⟶ (overlap c.val d.val).pt ↦
          g ≫ (overlap c.val d.val).π j) (agree c.val d.val hc)
        simpa only [leg, j, Category.assoc, widePullbackTupleFactorMap_π] using he
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    exact chain (connected label ⟨a, i.property.1⟩ ⟨b, i.property.2⟩)

variable (cover : ∀ i : I, ∃ a, i ∈ blocks a)
  (s : WidePullbackCone (fun i ↦ map k n (f i))) (hs : IsLimit s)
  (hp : ∀ a, IsLimit (piece a))

include connected overBase agree cover hs in
/-- Sparse overlap data glue uniquely in the supplied total limit. The prescribed base is
part of the conclusion, independently of whether there are any selected factors. -/
theorem existsUnique_widePullbackTuple_of_sparseOverlaps :
    ∃! z : T ⟶ s.pt, z ≫ s.base = base ∧ ∀ a,
      z ≫ widePullbackTupleFactorMap f (fun i : blocks a ↦ Subtype.val i) k n s (piece a)
        (hp a) = points a := by
  let e := widePullbackTupleFactorFamilyEquiv (T := T) f k n blocks piece overlap ho cover s hs hp
  let data : WideTupleFactorFamilyData f k n blocks piece overlap ho T :=
    ⟨base, points, overBase,
      widePullbackTupleFactorOverlap_of_connected f k n blocks piece overlap ho edges connected
        base points overBase agree⟩
  refine ⟨e.symm data, ⟨?_, ?_⟩, ?_⟩
  · exact widePullbackTupleFactorFamilyEquiv_symm_base f k n blocks piece overlap ho cover s hs hp
      data
  · intro a
    have h := congrArg (fun d : WideTupleFactorFamilyData f k n blocks piece overlap ho T ↦
      d.point a) (e.apply_symm_apply data)
    exact (widePullbackTupleFactorFamilyEquiv_point f k n blocks piece overlap ho cover s hs hp
      (e.symm data) a).symm.trans h
  · intro z hz
    apply e.injective
    rw [e.apply_symm_apply]
    apply WideTupleFactorFamilyData.ext
    · have h := widePullbackTupleFactorFamilyEquiv_symm_base f k n blocks piece overlap ho
        cover s hs hp (e z)
      change e.symm (e z) ≫ s.base = (e z).base at h
      rw [e.symm_apply_apply] at h
      exact h.symm.trans hz.1
    · funext a
      exact (widePullbackTupleFactorFamilyEquiv_point f k n blocks piece overlap ho cover s hs hp
        z a).trans (hz.2 a)

end CategoryTheory.higherInfinitesimalsTuple
