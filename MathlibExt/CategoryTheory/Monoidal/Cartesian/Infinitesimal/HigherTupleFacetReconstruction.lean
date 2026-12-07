/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleSelection

/-!
# Reconstruction of higher infinitesimal tuples from coordinate facets

A family of coordinate selectors suffices to reconstruct a higher tuple when each defining
word occurs in one selector. Agreement on shared coordinates then determines the global
coordinates, and all defining equations follow on the member containing the word.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory (toUnit)
open scoped CommRingObj RingObj

namespace CategoryTheory.higherInfinitesimalsTuple

universe v u w

/-- Every defining word can be lifted, including its repetitions, to one member of the cover. -/
@[expose]
def CoversWords {I : Type w} {arity : I → ℕ} {n : ℕ} (k : ℕ)
    (label : ∀ i, Fin (arity i) → Fin n) : Prop :=
  ∀ word : Fin (k + 1) → Fin n,
    ∃ i, ∃ localWord : Fin (k + 1) → Fin (arity i), ∀ t, label i (localWord t) = word t

private theorem label_covered {I : Type w} {arity : I → ℕ} {n k : ℕ}
    {label : ∀ i, Fin (arity i) → Fin n} (h : CoversWords k label) (j : Fin n) :
    ∃ i a, label i a = j := by
  obtain ⟨i, word, hw⟩ := h (fun _ ↦ j)
  exact ⟨i, word 0, hw 0⟩

local notation "HasTupleEqualizer[" R "," k "," n "]" =>
  HasEqualizer
    (PolynomialLocus.tupleMap R (Int.castRingHom (𝟙_ _ ⟶ R))
      (higherInfinitesimalEquations k n))
    (toUnit (∏ᶜ fun _ : Fin n ↦ R) ≫ PolynomialLocus.zeroPoint R (Fin (k + 1) → Fin n))

section Reconstruction

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  (R : C) [CommRingObj R] (k : ℕ) {I : Type w} {arity : I → ℕ} {n : ℕ}
  (label : ∀ i, Fin (arity i) → Fin n) {T : C}
  [∀ i, HasProduct (fun _ : Fin (arity i) ↦ R)]
  [∀ i, HasProduct (fun _ : Fin (k + 1) → Fin (arity i) ↦ R)]
  [∀ i, HasTupleEqualizer[R,k,arity i]]

/-- A family of local tuples agrees if the two reads of every shared source coordinate agree. -/
@[expose]
def CoordinateCompatible (z : ∀ i, T ⟶ higherInfinitesimalsTuple R k (arity i)) : Prop :=
  ∀ (i i' : I) (j : Fin (arity i)) (j' : Fin (arity i')), label i j = label i' j' →
    z i ≫ coord R k (arity i) j = z i' ≫ coord R k (arity i') j'

variable (h : CoversWords k label) (z : ∀ i, T ⟶ higherInfinitesimalsTuple R k (arity i))

private def gluedCoord (j : Fin n) : T ⟶ R :=
  let witness := label_covered h j
  z witness.choose ≫ coord R k _ witness.choose_spec.choose

private theorem gluedCoord_eq (agree : CoordinateCompatible R k label z)
    (i : I) (j : Fin (arity i)) :
    gluedCoord R k label h z (label i j) = z i ≫ coord R k (arity i) j := by
  unfold gluedCoord
  dsimp only
  apply agree
  exact (label_covered h (label i j)).choose_spec.choose_spec

variable [HasProduct (fun _ : Fin n ↦ R)]
  [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ R)] [HasTupleEqualizer[R,k,n]]

/-- Lift the global coordinates read from the compatible local tuples to the native locus.
The defining word uses the local equation in the member containing it. -/
def reconstructFromCover (agree : CoordinateCompatible R k label z) :
    T ⟶ higherInfinitesimalsTuple R k n :=
  lift R k n (gluedCoord R k label h z) (fun word ↦ by
    obtain ⟨i, localWord, hw⟩ := h word
    have he (t : Fin (k + 1)) : gluedCoord R k label h z (word t) =
        z i ≫ coord R k (arity i) (localWord t) := by
      rw [← hw t, gluedCoord_eq R k label h z agree]
    simpa only [he] using prod_coord R k (arity i) (z i) localWord)

/-- At a covered coordinate the reconstruction reads that coordinate of the local tuple. -/
@[reassoc (attr := simp)]
theorem reconstructFromCover_coord (agree : CoordinateCompatible R k label z)
    (i : I) (j : Fin (arity i)) :
    reconstructFromCover R k label h z agree ≫ coord R k n (label i j) =
      z i ≫ coord R k (arity i) j :=
  (lift_coord R k n _ _ _).trans (gluedCoord_eq R k label h z agree i j)

/-- Restricting the reconstructed tuple along a member's native selector recovers that tuple. -/
@[reassoc (attr := simp)]
theorem reconstructFromCover_select (agree : CoordinateCompatible R k label z) (i : I) :
    reconstructFromCover R k label h z agree ≫ select R k (label i) = z i := by
  apply hom_ext R k (arity i)
  intro j
  simp only [Category.assoc, select_coord, reconstructFromCover_coord]

/-- At each generalized stage, native restriction is a bijection onto compatible tuples on a
word cover. The inverse is the native lift `reconstructFromCover`. -/
def coverHomEquiv : (T ⟶ higherInfinitesimalsTuple R k n) ≃
    {z : ∀ i, T ⟶ higherInfinitesimalsTuple R k (arity i) // CoordinateCompatible R k label z} where
  toFun x := ⟨fun i ↦ x ≫ select R k (label i), fun i i' j j' he ↦ by
    simp only [Category.assoc, select_coord, he]⟩
  invFun family := reconstructFromCover R k label h family.val family.property
  left_inv x := by
    apply hom_ext R k n
    intro j
    obtain ⟨i, a, ha⟩ := label_covered h j
    rw [← ha, reconstructFromCover_coord, Category.assoc, select_coord]
  right_inv family := Subtype.ext (funext fun i ↦ reconstructFromCover_select R k label h
    family.val family.property i)

end Reconstruction

/-- If there are at least `k + 2` labels, the omitted-one facets contain every defining word. -/
theorem omittedOne_coversWords {m k : ℕ} (h : k + 2 ≤ m + 1) :
    CoversWords k (fun i : Fin (m + 1) ↦ i.succAbove) := by
  classical
  intro word
  have hn : ¬ Function.Surjective word := by
    intro hs
    have hc := Fintype.card_le_of_surjective _ hs
    simp only [Fintype.card_fin] at hc
    omega
  obtain ⟨i, hi⟩ := not_forall.mp hn
  have hx (t : Fin (k + 1)) : word t ≠ i := fun he ↦ hi ⟨t, he⟩
  choose localWord hw using fun t ↦ Fin.exists_succAbove_eq (hx t)
  exact ⟨i, localWord, hw⟩

end CategoryTheory.higherInfinitesimalsTuple
