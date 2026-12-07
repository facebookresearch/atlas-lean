/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleFacetReconstruction

/-! # Composing word covers of higher infinitesimal tuples -/

public noncomputable section

open CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory (toUnit)
open scoped CommRingObj RingObj

namespace CategoryTheory.higherInfinitesimalsTuple

universe v u w x

variable {I : Type w} {J : I → Type x} {arity : I → ℕ} {size : (i : I) → J i → ℕ}
  {n k : ℕ} {outer : ∀ i, Fin (arity i) → Fin n}
  {inner : ∀ i j, Fin (size i j) → Fin (arity i)}

local notation "composite" => (fun p : Σ i, J i ↦
  outer (Sigma.fst p) ∘ inner (Sigma.fst p) (Sigma.snd p))

/-- Lifting an ordered word first to an outer block and then to an inner block shows
that the composite selectors form a word cover. Both lifts preserve each position of the word. -/
theorem CoversWords.comp (h : CoversWords k outer) (hInner : ∀ i, CoversWords k (inner i)) :
    CoversWords k composite := by
  intro word
  obtain ⟨i, localWord, hi⟩ := h word
  obtain ⟨j, refinedWord, hj⟩ := hInner i localWord
  exact ⟨⟨i, j⟩, refinedWord, fun t ↦ (congrArg (outer i) (hj t)).trans (hi t)⟩

local notation "HasTupleEqualizer[" R "," k "," n "]" =>
  HasEqualizer
    (PolynomialLocus.tupleMap R (Int.castRingHom (𝟙_ _ ⟶ R))
      (higherInfinitesimalEquations k n))
    (toUnit (∏ᶜ fun _ : Fin n ↦ R) ≫ PolynomialLocus.zeroPoint R (Fin (k + 1) → Fin n))

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  (R : C) [CommRingObj R] {T : C}
  [∀ i j, HasProduct (fun _ : Fin (size i j) ↦ R)]
  [∀ i j, HasProduct (fun _ : Fin (k + 1) → Fin (size i j) ↦ R)]
  [∀ i j, HasTupleEqualizer[R,k,size i j]]
  {z : ∀ p : Σ i, J i, T ⟶ higherInfinitesimalsTuple R k (size p.1 p.2)}

/-- Agreement along the composite selectors implies agreement within each outer block. -/
theorem CoordinateCompatible.withinBlock (agree : CoordinateCompatible R k composite z) (i : I) :
    CoordinateCompatible R k (inner i) (fun j ↦ z ⟨i, j⟩) := by
  intro j j' a a' he
  exact agree ⟨i, j⟩ ⟨i, j'⟩ a a' (congrArg (outer i) he)

variable [∀ i, HasProduct (fun _ : Fin (arity i) ↦ R)]
  [∀ i, HasProduct (fun _ : Fin (k + 1) → Fin (arity i) ↦ R)]
  [∀ i, HasTupleEqualizer[R,k,arity i]]
  (hInner : ∀ i, CoversWords k (inner i))

local notation "localGlue(" agree ")" => (fun i ↦ reconstructFromCover R k (inner i)
  (hInner i) (fun j ↦ z (Sigma.mk i j)) (CoordinateCompatible.withinBlock R agree i))

/-- The native local reconstructions agree on the outer overlaps. A shared ambient label
is read through a covered coordinate in each outer block, even when the selectors repeat it. -/
theorem CoordinateCompatible.reconstructBlocks (agree : CoordinateCompatible R k composite z) :
    CoordinateCompatible R k outer (localGlue(agree)) := by
  intro i i' a a' he
  obtain ⟨j, word, hj⟩ := hInner i (fun _ ↦ a)
  obtain ⟨j', word', hj'⟩ := hInner i' (fun _ ↦ a')
  rw [← hj 0, ← hj' 0, reconstructFromCover_coord, reconstructFromCover_coord]
  exact agree ⟨i, j⟩ ⟨i', j'⟩ (word 0) (word' 0)
    ((congrArg (outer i) (hj 0)).trans (he.trans (congrArg (outer i') (hj' 0)).symm))

variable [HasProduct (fun _ : Fin n ↦ R)]
  [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ R)] [HasTupleEqualizer[R,k,n]]

/-- Reconstructing from the composite cover gives the same native tuple as reconstructing
inside the outer blocks and then reconstructing from the outer cover. -/
theorem reconstructFromCover_comp (h : CoversWords k outer)
    (agree : CoordinateCompatible R k composite z) :
    reconstructFromCover R k composite (CoversWords.comp h hInner) z agree =
      reconstructFromCover R k outer h (localGlue(agree))
        (CoordinateCompatible.reconstructBlocks R hInner agree) := by
  apply hom_ext R k n
  intro a
  obtain ⟨i, word, hi⟩ := h (fun _ ↦ a)
  obtain ⟨j, innerWord, hj⟩ := hInner i word
  let b := innerWord 0
  have hb : inner i j b = word 0 := hj 0
  have ha : outer i (word 0) = a := hi 0
  have hc : composite ⟨i, j⟩ b = a := (congrArg (outer i) hb).trans ha
  calc
    _ = z ⟨i, j⟩ ≫ coord R k (size i j) b := by
      rw [← hc, reconstructFromCover_coord]
    _ = _ := by
      rw [← ha, reconstructFromCover_coord, ← hb, reconstructFromCover_coord]

end CategoryTheory.higherInfinitesimalsTuple
