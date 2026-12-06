/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleSelection
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Block restriction for higher infinitesimal tuples

Splitting the labels of `Dₖ(m+n)` gives a monomorphism to `Dₖ(m) ⊗ Dₖ(n)` for the same
ring object. A pair of tuples lies in its image at a stage exactly when the length-`k+1`
products involving both blocks vanish. Repeated labels are included in these equations.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory (fst snd toUnit)
open scoped CommRingObj RingObj

namespace CategoryTheory.higherInfinitesimalsTuple

universe v u

local notation "HasTupleEqualizer[" R "," k "," n "]" =>
  HasEqualizer
    (PolynomialLocus.tupleMap R (Int.castRingHom (𝟙_ _ ⟶ R))
      (higherInfinitesimalEquations k n))
    (toUnit (∏ᶜ fun _ : Fin n ↦ R) ≫ PolynomialLocus.zeroPoint R (Fin (k + 1) → Fin n))

/-- A word is mixed when it has at least one label from each block. -/
def MixedWord {s m n : ℕ} (w : Fin s → Fin (m + n)) : Prop :=
  (∃ a i, w a = Fin.castAdd n i) ∧ (∃ b j, w b = Fin.natAdd m j)

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  (R : C) [CommRingObj R] (k : ℕ) {m n : ℕ}
  [HasProduct (fun _ : Fin m ↦ R)]
  [HasProduct (fun _ : Fin (k + 1) → Fin m ↦ R)] [HasTupleEqualizer[R,k,m]]
  [HasProduct (fun _ : Fin n ↦ R)]
  [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ R)] [HasTupleEqualizer[R,k,n]]

local notation "D[" n "]" => higherInfinitesimalsTuple R k n

/-- The concatenated coordinate morphisms of two generalized block tuples. -/
def blockCoords {T : C} (x : T ⟶ D[m]) (y : T ⟶ D[n]) : Fin (m + n) → (T ⟶ R) :=
  Fin.append (fun i ↦ x ≫ coord R k m i) (fun j ↦ y ≫ coord R k n j)

private theorem blockWords {T : C} (x : T ⟶ D[m]) (y : T ⟶ D[n])
    (h : ∀ w : Fin (k + 1) → Fin (m + n), MixedWord w → ∏ j, blockCoords R k x y (w j) = 0)
    (w : Fin (k + 1) → Fin (m + n)) : ∏ j, blockCoords R k x y (w j) = 0 := by
  classical
  by_cases hl : ∃ a i, w a = Fin.castAdd n i
  · by_cases hr : ∃ b j, w b = Fin.natAdd m j
    · exact h w ⟨hl, hr⟩
    · have hleft (a : Fin (k + 1)) : ∃ i, w a = Fin.castAdd n i :=
        (Fin.addCases (motive := fun z ↦ w a = z → ∃ i, w a = Fin.castAdd n i)
          (fun i hi ↦ ⟨i, hi⟩) (fun j hj ↦ (hr ⟨a, j, hj⟩).elim) (w a)) rfl
      choose word hw using hleft
      simpa only [hw, blockCoords, Fin.append_left] using prod_coord R k m x word
  · have hright (b : Fin (k + 1)) : ∃ j, w b = Fin.natAdd m j :=
      (Fin.addCases (motive := fun z ↦ w b = z → ∃ j, w b = Fin.natAdd m j)
        (fun i hi ↦ (hl ⟨b, i, hi⟩).elim) (fun j hj ↦ ⟨j, hj⟩) (w b)) rfl
    choose word hw using hright
    simpa only [hw, blockCoords, Fin.append_right] using prod_coord R k n y word

variable [HasProduct (fun _ : Fin (m + n) ↦ R)]
  [HasProduct (fun _ : Fin (k + 1) → Fin (m + n) ↦ R)] [HasTupleEqualizer[R,k,m + n]]

/-- Restrict a higher tuple to its first and second label blocks, using native selection. -/
def blockRestriction : D[m + n] ⟶ D[m] ⊗ D[n] :=
  CartesianMonoidalCategory.lift (select R k (Fin.castAdd n)) (select R k (Fin.natAdd m))

/-- The first projection of block restriction selects the first block. -/
@[reassoc (attr := simp)]
theorem blockRestriction_fst : blockRestriction R k ≫ fst D[m] D[n] =
    select R k (Fin.castAdd n) := CartesianMonoidalCategory.lift_fst _ _

/-- The second projection of block restriction selects the second block. -/
@[reassoc (attr := simp)]
theorem blockRestriction_snd : blockRestriction R k ≫ snd D[m] D[n] =
    select R k (Fin.natAdd m) := CartesianMonoidalCategory.lift_snd _ _

instance : Mono (blockRestriction R k (m := m) (n := n)) where
  right_cancellation x y h := by
    apply hom_ext R k (m + n)
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_)
    · simpa only [Category.assoc, blockRestriction_fst_assoc, select_coord] using
        congrArg (fun f ↦ f ≫ fst D[m] D[n] ≫ coord R k m i) h
    · simpa only [Category.assoc, blockRestriction_snd_assoc, select_coord] using
        congrArg (fun f ↦ f ≫ snd D[m] D[n] ≫ coord R k n j) h

/-- The native tuple lift of the concatenated coordinates when all mixed words vanish. -/
@[no_expose]
def blockLift {T : C} (x : T ⟶ D[m]) (y : T ⟶ D[n])
    (h : ∀ w : Fin (k + 1) → Fin (m + n), MixedWord w → ∏ j, blockCoords R k x y (w j) = 0) :
    T ⟶ D[m + n] := lift R k (m + n) (blockCoords R k x y) (blockWords R k x y h)

/-- The coordinates of the lift are the original concatenated coordinate morphisms. -/
@[reassoc (attr := simp)]
theorem blockLift_coord {T : C} (x : T ⟶ D[m]) (y : T ⟶ D[n])
    (h : ∀ w : Fin (k + 1) → Fin (m + n), MixedWord w → ∏ j, blockCoords R k x y (w j) = 0)
    (i : Fin (m + n)) : blockLift R k x y h ≫ coord R k (m + n) i = blockCoords R k x y i :=
  lift_coord R k (m + n) _ (blockWords R k x y h) i

/-- The lift restricts to the original pair of generalized elements. -/
@[reassoc (attr := simp)]
theorem blockLift_blockRestriction {T : C} (x : T ⟶ D[m]) (y : T ⟶ D[n])
    (h : ∀ w : Fin (k + 1) → Fin (m + n), MixedWord w → ∏ j, blockCoords R k x y (w j) = 0) :
    blockLift R k x y h ≫ blockRestriction R k = CartesianMonoidalCategory.lift x y := by
  apply CartesianMonoidalCategory.hom_ext
  · apply hom_ext R k m
    intro i
    simp only [Category.assoc, blockRestriction_fst_assoc, select_coord, blockLift_coord,
      blockCoords, Fin.append_left, CartesianMonoidalCategory.lift_fst_assoc]
  · apply hom_ext R k n
    intro j
    simp only [Category.assoc, blockRestriction_snd_assoc, select_coord, blockLift_coord,
      blockCoords, Fin.append_right, CartesianMonoidalCategory.lift_snd_assoc]

/-- A pair in the Cartesian product has exactly one lift if and only if the mixed equations
hold. The equations using only one block are already satisfied in its locus. -/
theorem existsUnique_blockLift_iff {T : C} (x : T ⟶ D[m]) (y : T ⟶ D[n]) :
    (∃! z : T ⟶ D[m + n], z ≫ blockRestriction R k = CartesianMonoidalCategory.lift x y) ↔
      ∀ w : Fin (k + 1) → Fin (m + n), MixedWord w → ∏ j, blockCoords R k x y (w j) = 0 := by
  constructor
  · rintro ⟨z, hz, -⟩ w _
    have hx : z ≫ select R k (Fin.castAdd n) = x := by
      simpa only [Category.assoc, blockRestriction_fst, CartesianMonoidalCategory.lift_fst] using
        congrArg (fun f ↦ f ≫ fst D[m] D[n]) hz
    have hy : z ≫ select R k (Fin.natAdd m) = y := by
      simpa only [Category.assoc, blockRestriction_snd, CartesianMonoidalCategory.lift_snd] using
        congrArg (fun f ↦ f ≫ snd D[m] D[n]) hz
    have hc : ∀ i, blockCoords R k x y i = z ≫ coord R k (m + n) i := Fin.addCases
      (fun i ↦ by simp only [blockCoords, Fin.append_left, ← hx, Category.assoc, select_coord])
      (fun j ↦ by simp only [blockCoords, Fin.append_right, ← hy, Category.assoc, select_coord])
    simpa only [hc] using prod_coord R k (m + n) z w
  · intro h
    exact ⟨blockLift R k x y h, blockLift_blockRestriction R k x y h,
      fun z hz ↦ (cancel_mono (blockRestriction R k)).mp
        (hz.trans (blockLift_blockRestriction R k x y h).symm)⟩

end CategoryTheory.higherInfinitesimalsTuple
