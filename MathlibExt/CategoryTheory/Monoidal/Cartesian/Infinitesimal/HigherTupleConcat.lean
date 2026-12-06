/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleBlockRestriction

/-!
# Concatenation of higher tuples with additive order bound

Concatenating a tuple of order `k` and one of order `l` over the same ring gives a tuple
of order `k+l`. A word of length `k+l+1` contains either `k+1` positions from the first
block or `l+1` from the second. The product over those positions vanishes, even when
several positions carry the same label. This does not require the mixed words of shorter
length to vanish.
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

private theorem prod_eq_zero_of_positions {I M : Type*} [Fintype I] [CommMonoidWithZero M]
    (positions : Finset I) {d : ℕ} (enough : d ≤ positions.card) (f : I → M)
    (vanish : ∀ e : Fin d → positions, ∏ i, f (e i) = 0) : ∏ i, f i = 0 := by
  classical
  obtain ⟨chosen, hsub, hcard⟩ := Finset.exists_subset_card_eq enough
  let enumerate := (Finset.equivFinOfCardEq hcard).symm
  let embed : Fin d → positions := fun i ↦ ⟨(enumerate i).val, hsub (enumerate i).property⟩
  have hchosen : ∏ i ∈ chosen, f i = 0 := calc
    _ = ∏ i : chosen, f i := by rw [Finset.univ_eq_attach, Finset.prod_attach]
    _ = ∏ i : Fin d, f (embed i) :=
      Fintype.prod_equiv enumerate.symm _ _ (fun i ↦ by simp [embed])
    _ = 0 := vanish embed
  rw [← Finset.prod_sdiff (Finset.subset_univ chosen), hchosen, mul_zero]

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  (R : C) [CommRingObj R] (k l m n : ℕ)
  [HasProduct (fun _ : Fin m ↦ R)]
  [HasProduct (fun _ : Fin (k + 1) → Fin m ↦ R)] [HasTupleEqualizer[R,k,m]]
  [HasProduct (fun _ : Fin n ↦ R)]
  [HasProduct (fun _ : Fin (l + 1) → Fin n ↦ R)] [HasTupleEqualizer[R,l,n]]

local notation "D[" k "," n "]" => higherInfinitesimalsTuple R k n

private theorem append_prod_eq_zero {T : C} (x : T ⟶ D[k,m]) (y : T ⟶ D[l,n])
    (word : Fin (k + l + 1) → Fin (m + n)) :
    (∏ j, Fin.append (fun i ↦ x ≫ coord R k m i) (fun i ↦ y ≫ coord R l n i) (word j)) = 0 := by
  classical
  let isLeft (i : Fin (k + l + 1)) : Prop := ∃ a, word i = Fin.castAdd n a
  let left := Finset.univ.filter isLeft
  let right := Finset.univ.filter (fun i ↦ ¬ isLeft i)
  have hcount := Finset.card_filter_add_card_filter_not (s := Finset.univ) isLeft
  change left.card + right.card = _ at hcount
  rw [Finset.card_univ, Fintype.card_fin] at hcount
  by_cases enough : k + 1 ≤ left.card
  · apply prod_eq_zero_of_positions left enough
    intro e
    have hl (i : Fin (k + 1)) : ∃ a, word (e i) = Fin.castAdd n a :=
      (Finset.mem_filter.mp (e i).property).2
    choose labels hlabels using hl
    simpa only [hlabels, Fin.append_left] using prod_coord R k m x labels
  · have enoughRight : l + 1 ≤ right.card := by omega
    apply prod_eq_zero_of_positions right enoughRight
    intro e
    have hr (i : Fin (l + 1)) : ∃ b, word (e i) = Fin.natAdd m b := by
      have notLeft : ¬ isLeft (e i) := (Finset.mem_filter.mp (e i).property).2
      exact Fin.addCases (motive := fun j ↦ word (e i) = j → ∃ b, word (e i) = Fin.natAdd m b)
        (fun a ha ↦ (notLeft ⟨a, ha⟩).elim) (fun b hb ↦ ⟨b, hb⟩) (word (e i)) rfl
    choose labels hlabels using hr
    simpa only [hlabels, Fin.append_right] using prod_coord R l n y labels

variable [HasProduct (fun _ : Fin (m + n) ↦ R)]
  [HasProduct (fun _ : Fin (k + l + 1) → Fin (m + n) ↦ R)]
  [HasTupleEqualizer[R,k + l,m + n]]

/-- Concatenate two blocks of higher infinitesimal coordinates with orders `k` and `l`.
The target's order is `k+l` and the two blocks use the same ring. -/
@[no_expose]
def concat : D[k,m] ⊗ D[l,n] ⟶ D[k + l,m + n] :=
  lift R (k + l) (m + n)
    (Fin.append (fun i ↦ fst _ _ ≫ coord R k m i) (fun j ↦ snd _ _ ≫ coord R l n j))
    (append_prod_eq_zero R k l m n (fst _ _) (snd _ _))

/-- A coordinate of the concatenation reads the corresponding coordinate in one input block. -/
@[reassoc (attr := simp)]
theorem concat_coord (i : Fin (m + n)) : concat R k l m n ≫ coord R (k + l) (m + n) i =
    Fin.append (fun j ↦ fst D[k,m] D[l,n] ≫ coord R k m j)
      (fun j ↦ snd D[k,m] D[l,n] ≫ coord R l n j) i :=
  lift_coord R (k + l) (m + n) _ _ i

variable [HasProduct (fun _ : Fin (k + l + 1) → Fin m ↦ R)] [HasTupleEqualizer[R,k + l,m]]
  [HasProduct (fun _ : Fin (k + l + 1) → Fin n ↦ R)] [HasTupleEqualizer[R,k + l,n]]

/-- Restricting to the first block of the concatenation retains each original first coordinate. -/
@[reassoc (attr := simp)]
theorem concat_blockRestriction_fst_coord (i : Fin m) :
    concat R k l m n ≫ blockRestriction R (k + l) ≫ fst D[k + l,m] D[k + l,n] ≫
      coord R (k + l) m i = fst D[k,m] D[l,n] ≫ coord R k m i := by
  rw [blockRestriction_fst_assoc, select_coord, concat_coord, Fin.append_left]

/-- Restricting to the second block of the concatenation retains each original second coordinate. -/
@[reassoc (attr := simp)]
theorem concat_blockRestriction_snd_coord (i : Fin n) :
    concat R k l m n ≫ blockRestriction R (k + l) ≫ snd D[k + l,m] D[k + l,n] ≫
      coord R (k + l) n i = snd D[k,m] D[l,n] ≫ coord R l n i := by
  rw [blockRestriction_snd_assoc, select_coord, concat_coord, Fin.append_right]

end CategoryTheory.higherInfinitesimalsTuple
