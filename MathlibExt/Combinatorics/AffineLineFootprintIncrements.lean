/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Image
import Mathlib.Tactic

/-!
# Affine line unions over selected slopes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.8, affine point-line incidences, pp. 124–125; §3.5.2, affine functions, p. 65.
Vadhan asks about a point-line incidence graph over a finite field. The marginal footprint formula
and simultaneous minimum for selected slopes are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.AffineLineFootprintIncrements
open Finset
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- **Number of plane points covered by the chosen affine lines.** Each selected
slope has one intercept. Points with the same abscissa contribute the number of distinct
ordinates at that abscissa, regardless of how many lines pass through the point.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.8, affine point-line incidences, pp. 124–125; §3.5.2, affine functions, p. 65.
Vadhan uses field point-line incidences. The footprint for a selected slope set is defined here.
-/
def footprint (S : Finset F) (b : F → F) := ∑ x : F,(S.image (fun s ↦ s*x+b s)).card

/-- **Quadratic intercepts minimize every selected slope footprint by exact marginal counts.**
Over a finite field, a new slope adds one line less the number of distinct abscissae where
it meets an old line. With the square of each slope as intercept these abscissae are all
different, in every characteristic. The resulting choice minimizes the whole footprint for
every finite slope set, and equality in a single insertion occurs exactly when distinct old
slopes give distinct crossings with the inserted line.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.8, affine point-line incidences, pp. 124–125; §3.5.2, affine functions, p. 65.
Vadhan asks about the expansion of the field incidence graph. The selected-slope marginal and the
minimizing square-intercept layout are proved here. -/
theorem minimize (S : Finset F) (b : F → F) :
    let B := fun s : F ↦ s^2
    (∀ a : F,a∉S → let c := fun s ↦ (b s-b a)/(a-s)
      footprint (insert a S) b+(S.image c).card=footprint S b+Fintype.card F ∧
        (footprint (insert a S) b+S.card=footprint S b+Fintype.card F ↔ Set.InjOn c S)) ∧
      footprint S B ≤ footprint S b := by
  classical
  intro B
  have inc (T : Finset F) (f : F → F) a (fresh : a∉T) : let c := fun s ↦ (f s-f a)/(a-s)
      footprint (insert a T) f+(T.image c).card=footprint T f+Fintype.card F := by
    intro c
    have hits x : a*x+f a∈T.image (fun s ↦ s*x+f s) ↔ x∈T.image c := by
      simp only [mem_image]; constructor
      · rintro ⟨s,st,eq⟩; refine ⟨s,st,?_⟩
        have ne : a≠s := fun h ↦ fresh (h.symm ▸ st)
        apply (div_eq_iff (sub_ne_zero.mpr ne)).mpr; linear_combination eq
      · rintro ⟨s,st,eq⟩; refine ⟨s,st,?_⟩
        have ne : a≠s := fun h ↦ fresh (h.symm ▸ st)
        have v := (div_eq_iff (sub_ne_zero.mpr ne)).mp eq
        linear_combination v
    have term x : ((insert a T).image (fun s ↦ s*x+f s)).card=
        (T.image (fun s ↦ s*x+f s)).card+(if x∈T.image c then 0 else 1) := by
      rw [image_insert]; by_cases h : x∈T.image c
      · simp [h,insert_eq_of_mem ((hits x).mpr h)]
      · simp [h,card_insert_of_notMem (fun m ↦ h ((hits x).mp m))]
    dsimp only [footprint]; simp_rw [term,sum_add_distrib]
    have num : (∑ x : F,if x∈T.image c then 0 else 1)=(T.image c)ᶜ.card := by
      have z := sum_boole (R := ℕ) (fun x ↦ x∉T.image c) univ
      simpa only [ite_not,Nat.cast_id,filter_notMem_eq_sdiff,compl_eq_univ_sdiff] using z
    rw [num,card_compl]; have := card_le_univ (T.image c); omega
  constructor
  · intro a ha c; have h := inc S b a ha; refine ⟨h,?_⟩
    change footprint (insert a S) b+(S.image c).card=footprint S b+Fintype.card F at h
    rw [← card_image_iff]; omega
  · induction S using Finset.induction_on with
    | empty => simp [footprint]
    | @insert a T fresh ih =>
      have u := inc T B a fresh; have v := inc T b a fresh; dsimp only at u v
      have inject : Set.InjOn (fun s ↦ (B s-B a)/(a-s)) T := by
        have value s (st : s∈T) : (B s-B a)/(a-s)= -(s+a) := by
          have ne : a≠s := fun h ↦ fresh (h.symm ▸ st)
          dsimp only [B]; apply (div_eq_iff (sub_ne_zero.mpr ne)).mpr; ring
        intro i hi j hj eq; dsimp only at eq; rw [value i hi,value j hj] at eq
        exact add_right_cancel (neg_injective eq)
      rw [card_image_of_injOn inject] at u
      have := card_image_le (s := T) (f := fun s ↦ (b s-b a)/(a-s)); omega

end MathlibExt.Combinatorics.AffineLineFootprintIncrements
