/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWideSparseCoverFiber
import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWideSparseCoverFiber

/-! # Stage restriction of incomplete wide higher-tuple cover fibers -/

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
  {I : Type w} {K : Type x} {T U : C} {B : CommRingObjCat C} {A : I → CommRingObjCat C}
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
  (s : WidePullbackCone (fun i ↦ map k n (f i))) (hs : IsLimit s)
  (edges : K → K → Prop)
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
  (hp : ∀ a, IsLimit (piece a)) (g : U ⟶ T)

local notation "restrict(" a ")" =>
  widePullbackTupleFactorMap f (fun i : blocks a ↦ Subtype.val i) k n s (piece a) (hp a)
local notation "Omitted" => {i : I // ¬ ∃ a, i ∈ blocks a}
local notation "Tuple[" i "]" => higherInfinitesimalsTuple (CommRingObjCat.X (A i)) k n

/-- Both directions of the original extension-fiber equivalence commute with precomposition.
The prescribed base, every block point, and every omitted choice are restricted along the
same stage map; the overlap equations are transported only on the supplied edges. -/
theorem widePullbackTupleSparseExtensionFiberEquiv_precomp :
    let here := widePullbackTupleSparseExtensionFiberEquiv f k n blocks piece
      base points overBase s hs edges overlap ho connected agree hp
    let there := widePullbackTupleSparseExtensionFiberEquiv f k n blocks piece
      (g ≫ base) (fun a ↦ g ≫ points a) (fun a ↦ by rw [Category.assoc, overBase a])
      s hs edges overlap ho connected (fun a b e ↦ by rw [Category.assoc, Category.assoc,
        agree a b e]) hp
    let onExtensions
        (z : {z : T ⟶ s.pt // z ≫ s.base = base ∧ ∀ a, z ≫ restrict(a) = points a}) :
        {z : U ⟶ s.pt // z ≫ s.base = g ≫ base ∧ ∀ a, z ≫ restrict(a) = g ≫ points a} :=
      ⟨g ≫ z.val, by rw [Category.assoc, z.property.1],
        fun a ↦ by rw [Category.assoc, z.property.2 a]⟩
    let onChoices (c : ∀ i : Omitted, {y : T ⟶ Tuple[i.val] // y ≫ map k n (f i.val) = base}) :
        ∀ i : Omitted, {y : U ⟶ Tuple[i.val] // y ≫ map k n (f i.val) = g ≫ base} :=
      fun i ↦ ⟨g ≫ (c i).val, by rw [Category.assoc, (c i).property]⟩
    (∀ z, there (onExtensions z) = onChoices (here z)) ∧
      (∀ c, there.symm (onChoices c) = onExtensions (here.symm c)) := by
  intro here there onExtensions onChoices
  have forward (z : _) : there (onExtensions z) = onChoices (here z) := by
    funext i
    apply Subtype.ext
    change (g ≫ z.val) ≫ s.π i.val = g ≫ z.val ≫ s.π i.val
    exact Category.assoc _ _ _
  refine ⟨forward, fun c ↦ ?_⟩
  apply Subtype.ext
  let overMoved (a : K) : (g ≫ points a) ≫ (piece a).base = g ≫ base := by
    rw [Category.assoc, overBase a]
  change sparseExtensionLift f k n blocks piece (g ≫ base) (fun a ↦ g ≫ points a)
    overMoved s hs (onChoices c) = g ≫ sparseExtensionLift f k n blocks piece base points
      overBase s hs c
  apply WidePullbackCone.IsLimit.hom_ext hs
  · rw [Category.assoc, sparseExtensionLift, WidePullbackCone.IsLimit.lift_base,
      sparseExtensionLift, WidePullbackCone.IsLimit.lift_base]
  · intro i
    rw [Category.assoc, sparseExtensionLift, WidePullbackCone.IsLimit.lift_π,
      sparseExtensionLift, WidePullbackCone.IsLimit.lift_π]
    classical
    by_cases h : ∃ a, i ∈ blocks a
    · simp only [sparseExtensionLeg, dite_eq_left h, Category.assoc]
    · simp only [sparseExtensionLeg, dite_eq_right h]
      rfl

end CategoryTheory.higherInfinitesimalsTuple
