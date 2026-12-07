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

/-!
# Refinement of incomplete wide higher-tuple extension fibers

Enlarging the prescribed blocks does not change the ambient tuple of an
extension. In the old omitted-factor coordinates, the image is cut out by
fixing exactly the newly covered coordinates to their prescribed values.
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
  {I : Type w} {K L : Type x} {T : C} {B : CommRingObjCat C} {A : I → CommRingObjCat C}
  (f : ∀ i, A i ⟶ B) (k n : ℕ)
  [HasProduct (fun _ : Fin n ↦ B.X)] [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ B.X)]
  [HasTupleEqualizer[B.X,k,n]]
  [∀ i, HasProduct (fun _ : Fin n ↦ (A i).X)]
  [∀ i, HasProduct (fun _ : Fin (k + 1) → Fin n ↦ (A i).X)]
  [∀ i, HasTupleEqualizer[(A i).X,k,n]]
  (oldBlocks : K → Set I) (newBlocks : L → Set I)
  (oldPiece : ∀ a, WidePullbackCone (fun i : oldBlocks a ↦ map k n (f i)))
  (newPiece : ∀ a, WidePullbackCone (fun i : newBlocks a ↦ map k n (f i)))
  (base : T ⟶ higherInfinitesimalsTuple B.X k n)
  (oldPoints : ∀ a, T ⟶ (oldPiece a).pt) (newPoints : ∀ a, T ⟶ (newPiece a).pt)
  (s : WidePullbackCone (fun i ↦ map k n (f i)))
  (oldLimit : ∀ a, IsLimit (oldPiece a)) (newLimit : ∀ a, IsLimit (newPiece a))

local notation "Tuple[" i "]" => higherInfinitesimalsTuple (CommRingObjCat.X (A i)) k n
variable (oldBase : ∀ a, oldPoints a ≫ (oldPiece a).base = base)
  (parent : K → L) (contained : ∀ a, oldBlocks a ⊆ newBlocks (parent a))
  (refines : ∀ a, newPoints (parent a) ≫
      widePullbackTupleFactorMap (fun i : newBlocks (parent a) ↦ f i)
        (fun i : oldBlocks a ↦ ⟨i.val, contained a i.property⟩)
        k n (newPiece (parent a)) (oldPiece a) (oldLimit a) = oldPoints a)

/-- Forget the added block conditions without changing the ambient tuple. -/
def widePullbackTupleSparseRefinementMap :
    {z : T ⟶ s.pt // z ≫ s.base = base ∧ ∀ a,
      z ≫ widePullbackTupleFactorMap f (fun i : newBlocks a ↦ Subtype.val i) k n
        s (newPiece a) (newLimit a) = newPoints a} →
    {z : T ⟶ s.pt // z ≫ s.base = base ∧ ∀ a,
      z ≫ widePullbackTupleFactorMap f (fun i : oldBlocks a ↦ Subtype.val i) k n
        s (oldPiece a) (oldLimit a) = oldPoints a} := by
  intro z
  refine ⟨z.val, z.property.1, fun a ↦ ?_⟩
  apply WidePullbackCone.IsLimit.hom_ext (oldLimit a)
  · rw [Category.assoc, widePullbackTupleFactorMap_base, z.property.1, oldBase a]
  · intro i
    let j : newBlocks (parent a) := ⟨i.val, contained a i.property⟩
    have h₁ := congrArg (fun w : T ⟶ (newPiece (parent a)).pt ↦ w ≫ (newPiece (parent a)).π j)
      (z.property.2 (parent a))
    have h₂ := congrArg (fun w : T ⟶ (oldPiece a).pt ↦ w ≫ (oldPiece a).π i) (refines a)
    simp only [Category.assoc, widePullbackTupleFactorMap_π] at h₁ h₂ ⊢
    exact h₁.trans h₂

variable (newBase : ∀ a, newPoints a ≫ (newPiece a).base = base) (hs : IsLimit s)

variable (oldEdges : K → K → Prop)
  (oldOverlap : ∀ a b, oldEdges a b →
    WidePullbackCone (fun i : (oldBlocks a ∩ oldBlocks b : Set I) ↦ map k n (f i)))
  (oldHo : ∀ a b (e : oldEdges a b), IsLimit (oldOverlap a b e))
  (oldConnected : ∀ i : I, ∀ a b : {a : K // i ∈ oldBlocks a},
    Relation.EqvGen (fun a b : {a : K // i ∈ oldBlocks a} ↦ oldEdges a.val b.val) a b)
  (oldAgree : ∀ a b (e : oldEdges a b),
    oldPoints a ≫ widePullbackTupleFactorMap (fun i : oldBlocks a ↦ f i)
      (fun i : (oldBlocks a ∩ oldBlocks b : Set I) ↦ ⟨i.val, i.property.1⟩)
      k n (oldPiece a) (oldOverlap a b e) (oldHo a b e) =
    oldPoints b ≫ widePullbackTupleFactorMap (fun i : oldBlocks b ↦ f i)
      (fun i : (oldBlocks a ∩ oldBlocks b : Set I) ↦ ⟨i.val, i.property.2⟩)
      k n (oldPiece b) (oldOverlap a b e) (oldHo a b e))

variable (newEdges : L → L → Prop)
  (newOverlap : ∀ a b, newEdges a b →
    WidePullbackCone (fun i : (newBlocks a ∩ newBlocks b : Set I) ↦ map k n (f i)))
  (newHo : ∀ a b (e : newEdges a b), IsLimit (newOverlap a b e))
  (newConnected : ∀ i : I, ∀ a b : {a : L // i ∈ newBlocks a},
    Relation.EqvGen (fun a b : {a : L // i ∈ newBlocks a} ↦ newEdges a.val b.val) a b)
  (newAgree : ∀ a b (e : newEdges a b),
    newPoints a ≫ widePullbackTupleFactorMap (fun i : newBlocks a ↦ f i)
      (fun i : (newBlocks a ∩ newBlocks b : Set I) ↦ ⟨i.val, i.property.1⟩)
      k n (newPiece a) (newOverlap a b e) (newHo a b e) =
    newPoints b ≫ widePullbackTupleFactorMap (fun i : newBlocks b ↦ f i)
      (fun i : (newBlocks a ∩ newBlocks b : Set I) ↦ ⟨i.val, i.property.2⟩)
      k n (newPiece b) (newOverlap a b e) (newHo a b e))

local notation "oldEquiv" => widePullbackTupleSparseExtensionFiberEquiv
  f k n oldBlocks oldPiece base oldPoints oldBase s hs oldEdges
  oldOverlap oldHo oldConnected oldAgree oldLimit
local notation "newEquiv" => widePullbackTupleSparseExtensionFiberEquiv
  f k n newBlocks newPiece base newPoints newBase s hs newEdges
  newOverlap newHo newConnected newAgree newLimit
local notation "restrictExtension" => widePullbackTupleSparseRefinementMap
  f k n oldBlocks newBlocks oldPiece newPiece base oldPoints newPoints s oldLimit newLimit
  oldBase parent contained refines

/-- A still omitted label keeps precisely its chosen tuple under refinement. -/
theorem widePullbackTupleSparseRefinement_omitted
    (y : (∀ i : {i : I // ¬∃ a, i ∈ newBlocks a},
      {y : T ⟶ Tuple[i.val] // y ≫ map k n (f i.val) = base}))
    (i : {i : I // ¬∃ a, i ∈ newBlocks a}) :
    oldEquiv (restrictExtension ((newEquiv).symm y))
      ⟨i.val, fun ⟨a, h⟩ ↦ i.property ⟨parent a, contained a h⟩⟩ = y i := by
  apply Subtype.ext
  have e := congrArg (fun c : (∀ i : {i : I // ¬∃ a, i ∈ newBlocks a},
      {y : T ⟶ Tuple[i.val] // y ≫ map k n (f i.val) = base}) ↦ (c i).val)
    ((newEquiv).apply_symm_apply y)
  exact e

/-- An old choice lies in the image precisely when every newly covered coordinate
is the prescribed projection of its new block. -/
theorem mem_range_widePullbackTupleSparseRefinement_iff
    (x : (∀ i : {i : I // ¬∃ a, i ∈ oldBlocks a},
      {y : T ⟶ Tuple[i.val] // y ≫ map k n (f i.val) = base})) :
    x ∈ Set.range (fun y : (∀ i : {i : I // ¬∃ a, i ∈ newBlocks a},
      {y : T ⟶ Tuple[i.val] // y ≫ map k n (f i.val) = base}) ↦
        oldEquiv (restrictExtension ((newEquiv).symm y))) ↔
      ∀ a : L, ∀ i : newBlocks a, ∀ h : ¬∃ b, i.val ∈ oldBlocks b,
        (x ⟨i.val, h⟩).val = newPoints a ≫ (newPiece a).π i := by
  have read (y : (∀ i : {i : I // ¬∃ a, i ∈ newBlocks a},
      {y : T ⟶ Tuple[i.val] // y ≫ map k n (f i.val) = base})) (a : L) (i : newBlocks a)
      (h : ¬∃ b, i.val ∈ oldBlocks b) :
      ((oldEquiv (restrictExtension ((newEquiv).symm y))) ⟨i.val, h⟩).val =
        newPoints a ≫ (newPiece a).π i := by
    have he := congrArg (fun w : T ⟶ (newPiece a).pt ↦ w ≫ (newPiece a).π i)
      (((newEquiv).symm y).property.2 a)
    rw [Category.assoc, widePullbackTupleFactorMap_π] at he
    exact he
  constructor
  · rintro ⟨y, rfl⟩ a i h
    exact read y a i h
  · intro hx
    let y : (∀ i : {i : I // ¬∃ a, i ∈ newBlocks a},
      {y : T ⟶ Tuple[i.val] // y ≫ map k n (f i.val) = base}) := fun i ↦
      x ⟨i.val, fun ⟨a, h⟩ ↦ i.property ⟨parent a, contained a h⟩⟩
    refine ⟨y, ?_⟩
    funext i
    apply Subtype.ext
    by_cases covered : ∃ a, i.val ∈ newBlocks a
    · obtain ⟨a, ha⟩ := covered
      exact (read y a ⟨i.val, ha⟩ i.property).trans (hx a ⟨i.val, ha⟩ i.property).symm
    · let j : {i : I // ¬∃ a, i ∈ newBlocks a} := ⟨i.val, covered⟩
      have q := congrArg (fun c : (∀ i : {i : I // ¬∃ a, i ∈ newBlocks a},
      {y : T ⟶ Tuple[i.val] // y ≫ map k n (f i.val) = base}) ↦ (c j).val)
        ((newEquiv).apply_symm_apply y)
      exact q

end CategoryTheory.higherInfinitesimalsTuple
