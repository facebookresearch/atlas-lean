/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ZeckendorfTruncationBoundary
import Mathlib.Order.Filter.AtTopBot.Basic

open MetaMathlibExt

namespace ZeckendorfOrderAddTwoTest

/-- Check a proposed output from an explicitly identified first pair of zeros. -/
private theorem step_eq {x y : ℕ → Bool} {j : ℕ}
    (hstop : 2 ≤ j ∧ x j = false ∧ x (j + 1) = false)
    (hmin : ∀ i < j, ¬(2 ≤ i ∧ x i = false ∧ x (i + 1) = false))
    (hy : ∀ i, y i = true ↔ i = j ∨ (j < i ∧ x i = true)) :
    zeckOdometer x = y := by
  funext i
  apply Bool.eq_iff_iff.mpr
  rw [zeckOdometer_apply_eq_true_iff, hy]
  constructor
  · rintro (⟨hi, hmin'⟩ | ⟨hxi, a, hai, ha⟩)
    · rcases lt_trichotomy i j with hij | rfl | hji
      · exact (hmin i hij hi).elim
      · exact Or.inl rfl
      · exact (hmin' j hji hstop).elim
    · have hja : j ≤ a := le_of_not_gt fun haj => hmin a haj ha
      exact Or.inr ⟨hja.trans_lt hai, hxi⟩
  · rintro (rfl | ⟨hji, hxi⟩)
    · exact Or.inl ⟨hstop, hmin⟩
    · exact Or.inr ⟨hxi, j, hji, hstop⟩

/-- Count the two changes at indices four and five using the truncation recurrence. -/
private theorem variation_two_of_swap {x y : ℕ → Bool} (hcalc : zeckOdometer^[2] x = y)
    (h2 : y 2 = x 2) (h3 : y 3 = x 3) (hx4 : x 4 = true) (hy4 : y 4 = false)
    (hx5 : x 5 = false) (hy5 : y 5 = true) (htail : ∀ i, 5 < i → y i = x i) :
    zeckAdicVariation 2 x = 0 := by
  have hbase : zeckAdicTruncVariation 2 5 x = 0 := by
    rw [zeckAdicTruncVariation_succ 2 x (k := 4) (by decide),
      zeckAdicTruncVariation_succ 2 x (k := 3) (by decide),
      zeckAdicTruncVariation_succ 2 x (k := 2) (by decide),
      zeckAdicTruncVariation_succ 2 x le_rfl,
      zeckAdicTruncVariation_eq_zero_of_le_one 2 x le_rfl, hcalc]
    simp [h2, h3, hx4, hy4, hx5, hy5]
  apply zeckAdicVariation_eq_of_eventually
  refine Filter.eventually_atTop.2 ⟨5, fun k hk => ?_⟩
  induction k, hk using Nat.le_induction with
  | base => exact hbase
  | succ k hk ih =>
    rw [zeckAdicTruncVariation_succ 2 x (by omega), hcalc, htail (k + 1) (by omega), ih,
      zero_add, sub_self]

-- At `ℓ = 3`, adding `F₃ = 2` takes the single digit at 4 to a single digit at 5 (3 → 5).
-- Compute both odometer steps and the eventual variation without using the proposition.
example : zeckAdicVariation 2 (fun i => decide (i = 4)) = 0 := by
  let x : ℕ → Bool := fun i => decide (i = 4)
  let z : ℕ → Bool := fun i => decide (i = 2 ∨ i = 4)
  let y : ℕ → Bool := fun i => decide (i = 5)
  have h₁ : zeckOdometer x = z := by
    refine step_eq (j := 2) (by decide) (fun i hi h => ?_) (fun i => ?_)
    · omega
    · simp only [x, z, decide_eq_true_eq]
      omega
  have h₂ : zeckOdometer z = y := by
    refine step_eq (j := 5) (by decide) (fun i hi => ?_) (fun i => ?_)
    · simp only [z, decide_eq_false_iff_not]
      omega
    · simp only [z, y, decide_eq_true_eq]
      omega
  have hcalc : zeckOdometer^[2] x = y := by
    change zeckOdometer (zeckOdometer x) = y
    rw [h₁, h₂]
  exact variation_two_of_swap hcalc (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (fun i hi => by simp [y, show i ≠ 4 by omega, show i ≠ 5 by omega])

-- With a lower digit at 2 and a higher digit at 7, the same swap sends 17 to 19.
-- Both the lower remainder and the higher tail are retained.
example : zeckAdicVariation 2 (fun i => decide (i = 2 ∨ i = 4 ∨ i = 7)) = 0 := by
  let x : ℕ → Bool := fun i => decide (i = 2 ∨ i = 4 ∨ i = 7)
  let z : ℕ → Bool := fun i => decide (i = 5 ∨ i = 7)
  let y : ℕ → Bool := fun i => decide (i = 2 ∨ i = 5 ∨ i = 7)
  have h₁ : zeckOdometer x = z := by
    refine step_eq (j := 5) (by decide) (fun i hi => ?_) (fun i => ?_)
    · simp only [x, decide_eq_false_iff_not]
      omega
    · simp only [x, z, decide_eq_true_eq]
      omega
  have h₂ : zeckOdometer z = y := by
    refine step_eq (j := 2) (by decide) (fun i hi h => ?_) (fun i => ?_)
    · omega
    · simp only [z, y, decide_eq_true_eq]
      omega
  have hcalc : zeckOdometer^[2] x = y := by
    change zeckOdometer (zeckOdometer x) = y
    rw [h₁, h₂]
  exact variation_two_of_swap hcalc (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (fun i hi => by simp [y, show i ≠ 4 by omega, show i ≠ 5 by omega])

-- The public proposition applies at the smallest index it covers.
example {x : ℕ → Bool} (hx : x ∈ zeckAdic ∩ zeckNIZ 2 5) : zeckAdicVariation 2 x = 0 :=
  zeckNIZ_fib_variation_order_add_two (ℓ := 3) le_rfl x hx

-- The stopped carry sets digit 5 and preserves digit 7 when adding 2 to 17.
example :
    let x : ℕ → Bool := fun i => decide (i = 2 ∨ i = 4 ∨ i = 7)
    zeckOdometer^[2] x 5 = true ∧ zeckOdometer^[2] x 7 = true := by
  intro x
  have hx : x ∈ zeckAdic := by
    refine mem_zeckAdic_iff.mpr ⟨by decide, by decide, fun i _ hi => ?_⟩
    simp only [x, decide_eq_true_eq, decide_eq_false_iff_not] at hi ⊢
    omega
  have h5 := zeckOdometer_iterate_eq_of_two_zeros (ℓ := 3) (r := 2) hx
    (by decide) (by decide) (by decide) (by decide) 5
  have h7 := zeckOdometer_iterate_eq_of_two_zeros (ℓ := 3) (r := 2) hx
    (by decide) (by decide) (by decide) (by decide) 7
  have hs : (∑ i ∈ Finset.Icc 2 (3 + 1), if x i then Nat.fib i else 0) + 2 = 6 := by
    decide +kernel
  rw [ite_eq_left (by decide : (5 : ℕ) ≤ 3 + 2), hs] at h5
  rw [ite_eq_right (by decide : ¬(7 : ℕ) ≤ 3 + 2)] at h7
  -- Six is F₂ + F₅. Read digit 5 via the zero-step identity on those explicit digits.
  let y : ℕ → Bool := fun i => decide (i = 2 ∨ i = 5)
  have hy : y ∈ zeckAdic := by
    refine mem_zeckAdic_iff.mpr ⟨by decide, by decide, fun i _ hi => ?_⟩
    simp only [y, decide_eq_true_eq, decide_eq_false_iff_not] at hi ⊢
    omega
  have hz := zeckOdometer_iterate_eq_of_two_zeros (ℓ := 4) (r := 0) hy
    (by decide) (by decide) (by decide) (by decide) 5
  have hsum : (∑ i ∈ Finset.Icc 2 (4 + 1), if y i then Nat.fib i else 0) + 0 = 6 := by
    decide +kernel
  rw [ite_eq_left (by decide : (5 : ℕ) ≤ 4 + 2), hsum] at hz
  exact ⟨h5.trans hz.symm, h7.trans (by decide)⟩

end ZeckendorfOrderAddTwoTest
