/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Order.Filter.AtTopBot.Basic
import MathlibExt.NumberTheory.ZeckendorfTruncationBoundary
import MathlibExt.NumberTheory.ZeckendorfVariationOne

open Filter MetaMathlibExt

private def evenCylinder (i : ℕ) : Bool := decide (i = 3 ∨ i = 6)
private def oddCylinder (i : ℕ) : Bool := decide (i = 2 ∨ i = 4 ∨ i = 7)

private theorem evenCylinder_mem : evenCylinder ∈ zeckAdic := by
  refine mem_zeckAdic_iff.mpr ⟨by decide, by decide, ?_⟩
  intro i _ hi
  simp [evenCylinder] at hi ⊢
  omega

private theorem oddCylinder_mem : oddCylinder ∈ zeckAdic := by
  refine mem_zeckAdic_iff.mpr ⟨by decide, by decide, ?_⟩
  intro i _ hi
  simp [oddCylinder] at hi ⊢
  omega

private theorem stable_from {x : ℕ → Bool} {j : ℕ} (hj : 1 ≤ j)
    (hT : ∀ i > j, zeckOdometer x i = x i) :
    ∀ k ≥ j, zeckAdicTruncVariation 1 k x = zeckAdicTruncVariation 1 j x := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    simpa only [Function.iterate_one, hT (k + 1) (by omega), add_sub_cancel_right, ih] using
      zeckAdicTruncVariation_succ 1 x (hj.trans hk)

private theorem evenCylinder_high_digits (i : ℕ) (hi : 4 < i) :
    zeckOdometer evenCylinder i = evenCylinder i := by
  simpa only [Function.iterate_one] using
    zeckOdometer_iterate_high_digits evenCylinder_mem (ℓ := 2) (r := 1)
      (by decide) (by decide) (by decide) (by decide) i (by omega)

-- The lower pair (x₃,x₂) is (1,0), the first 00 is (x₅,x₄), and the one at x₆ survives.
example : evenCylinder 5 = false ∧ evenCylinder 4 = false ∧
    evenCylinder 3 = true ∧ evenCylinder 2 = false ∧
    zeckOdometer evenCylinder 6 = true ∧
    ∀ k ≥ 4, zeckAdicTruncVariation 1 k evenCylinder = zeckAdicTruncVariation 1 4 evenCylinder :=
  ⟨by decide, by decide, by decide, by decide,
    (evenCylinder_high_digits 6 (by decide)).trans (by decide),
    stable_from (by decide) evenCylinder_high_digits⟩

-- The hand-computed carry for 10 + 1 = 11 replaces bit 3 by bit 4, retaining bit 6.
example : zeckAdicTruncVariation 1 2 evenCylinder = 0 ∧
    zeckAdicTruncVariation 1 3 evenCylinder = -1 ∧
    zeckAdicTruncVariation 1 4 evenCylinder = 0 ∧
    zeckAdicTruncVariation 1 6 evenCylinder = 0 ∧
    zeckAdicVariation 1 evenCylinder = 0 := by
  have hpair : 2 ≤ (4 : ℕ) ∧ evenCylinder 4 = false ∧ evenCylinder 5 = false := by decide
  have hmin (i : ℕ) (hi : i < 4) :
      ¬ (2 ≤ i ∧ evenCylinder i = false ∧ evenCylinder (i + 1) = false) := by
    simp only [evenCylinder, decide_eq_false_iff_not]
    omega
  have hbelow (i : ℕ) (hi : i < 4) : zeckOdometer evenCylinder i = false := by
    apply Bool.eq_false_iff.mpr
    intro ht
    rcases zeckOdometer_apply_eq_true_iff.mp ht with ⟨h, -⟩ | ⟨-, j, hj, h⟩
    · exact hmin i hi h
    · exact hmin j (hj.trans hi) h
  have hcarry : zeckOdometer evenCylinder 4 = true :=
    zeckOdometer_apply_eq_true_iff.mpr (Or.inl ⟨hpair, hmin⟩)
  have step (k : ℕ) (hk : 1 ≤ k) := zeckAdicTruncVariation_succ 1 evenCylinder hk
  simp only [Function.iterate_one] at step
  have h2 : zeckAdicTruncVariation 1 2 evenCylinder = 0 := by
    simpa [evenCylinder, hbelow 2 (by decide),
      zeckAdicTruncVariation_eq_zero_of_le_one 1 evenCylinder le_rfl] using step 1 (by decide)
  have h3 : zeckAdicTruncVariation 1 3 evenCylinder = -1 := by
    simpa [evenCylinder, hbelow 3 (by decide), h2] using step 2 (by decide)
  have h4 : zeckAdicTruncVariation 1 4 evenCylinder = 0 := by
    simpa [evenCylinder, hcarry, h3] using step 3 (by decide)
  have hstable (k : ℕ) (hk : 4 ≤ k) : zeckAdicTruncVariation 1 k evenCylinder = 0 :=
    (stable_from (by decide) evenCylinder_high_digits k hk).trans h4
  exact ⟨h2, h3, h4, hstable 6 (by decide),
    zeckAdicVariation_eq_of_eventually (eventually_atTop.mpr ⟨4, hstable⟩)⟩

example : zeckAdicVariation 1 evenCylinder = 0 := by
  simpa using (zeckAdicVariation_one_of_mem_cylinder_even evenCylinder_mem (d := 1)
    (by decide) (by decide) (fun i hi hid => by
      obtain rfl : i = 1 := by omega
      decide)).1

-- The lower digits (x₄,x₃,x₂) are (1,0,1), and the first 00 is (x₆,x₅).
example : oddCylinder 6 = false ∧ oddCylinder 5 = false ∧ oddCylinder 4 = true ∧
    oddCylinder 3 = false ∧ oddCylinder 2 = true ∧
    zeckOdometer oddCylinder 7 = true ∧
    ∀ k ≥ 5, zeckAdicTruncVariation 1 k oddCylinder = zeckAdicTruncVariation 1 5 oddCylinder := by
  have hT (i : ℕ) (hi : 5 < i) : zeckOdometer oddCylinder i = oddCylinder i := by
    simpa only [Function.iterate_one] using
      zeckOdometer_iterate_high_digits oddCylinder_mem (ℓ := 3) (r := 1)
        (by decide) (by decide) (by decide) (by decide) i (by omega)
  exact ⟨by decide, by decide, by decide, by decide, by decide,
    (hT 7 (by decide)).trans (by decide), stable_from (by decide) hT⟩

-- With no alternating prefix, adding one sets bit 2 and increases the count by one.
example : zeckAdicTruncVariation 1 2 (fun _ => false) = 1 ∧
    zeckAdicTruncVariation 1 3 (fun _ => false) = 1 ∧
    zeckAdicVariation 1 (fun _ => false) = 1 := by
  let x : ℕ → Bool := fun _ => false
  have hpair : 2 ≤ (2 : ℕ) ∧ x 2 = false ∧ x (2 + 1) = false := by decide
  have hT : zeckOdometer x 2 = true :=
    zeckOdometer_apply_eq_true_iff.mpr (Or.inl ⟨hpair, fun i hi h => by omega⟩)
  have h2 : zeckAdicTruncVariation 1 2 x = 1 := by
    simpa [Function.iterate_one, hT, x, zeckAdicTruncVariation_eq_zero_of_le_one 1 x le_rfl]
      using zeckAdicTruncVariation_succ 1 x (k := 1) le_rfl
  have htail (i : ℕ) (hi : 2 < i) : zeckOdometer x i = x i := by
    change zeckOdometer x i = false
    apply Bool.eq_false_iff.mpr
    intro ht
    rcases zeckOdometer_apply_eq_true_iff.mp ht with ⟨-, hmin⟩ | ⟨h, -⟩
    · exact hmin 2 hi hpair
    · exact Bool.false_ne_true h
  have hstable (k : ℕ) (hk : 2 ≤ k) : zeckAdicTruncVariation 1 k x = 1 :=
    (stable_from (by decide) htail k hk).trans h2
  exact ⟨h2, hstable 3 (by decide),
    zeckAdicVariation_eq_of_eventually (eventually_atTop.mpr ⟨2, hstable⟩)⟩

-- For the odd cylinder with d = 0, the first zero pair is instead at digit 3.
example :
    zeckAdicTruncVariation 1 3 (fun i => decide (i = 2)) =
      zeckAdicTruncVariation 1 2 (fun i => decide (i = 2)) + 1 := by
  let x : ℕ → Bool := fun i => decide (i = 2)
  have hT : zeckOdometer x 3 = true := by
    refine zeckOdometer_apply_eq_true_iff.mpr (Or.inl ⟨by decide, ?_⟩)
    rintro i hi ⟨hi', h, -⟩
    obtain rfl : i = 2 := by omega
    simp [x] at h
  have hx : x 3 = false := by decide
  simpa only [Function.iterate_one, hT, hx, Bool.toNat_true, Bool.toNat_false, Nat.cast_one,
    Nat.cast_zero, sub_zero] using zeckAdicTruncVariation_succ 1 x (k := 2) (by decide)

private def alternating (p i : ℕ) : Bool := decide (2 ≤ i ∧ i % 2 = p)

-- For each phase (even or odd ones), no consecutive zeros occur above the unit digit,
-- and the truncated variation strictly decreases at arbitrarily large indices.
example (p : ℕ) (hp : p ≤ 1) : alternating p ∈ zeckAdic ∧
    (∀ i ≥ 2, alternating p i = true ∨ alternating p (i + 1) = true) ∧
    ¬ (∃ d, ∀ᶠ k in atTop, zeckAdicTruncVariation 1 k (alternating p) = d) := by
  have hmem : alternating p ∈ zeckAdic := by
    refine mem_zeckAdic_iff.mpr ⟨by simp [alternating], by simp [alternating], ?_⟩
    intro i _ hi
    simp [alternating] at hi ⊢
    omega
  have halt (i : ℕ) (hi : 2 ≤ i) : alternating p i = true ∨ alternating p (i + 1) = true := by
    simp [alternating, hi, show 2 ≤ i + 1 by omega]
    omega
  refine ⟨hmem, halt, ?_⟩
  rintro ⟨d, hd⟩
  obtain ⟨n, hn⟩ := eventually_atTop.mp hd
  let k := 2 * n + 3 + p
  have hk : 1 ≤ k := by dsimp [k]; omega
  have hbit : alternating p (k + 1) = true := by
    simp only [alternating, decide_eq_true_eq]
    dsimp [k]
    omega
  have hno (i : ℕ) : ¬(2 ≤ i ∧ alternating p i = false ∧ alternating p (i + 1) = false) := by
    rintro ⟨hi, h₀, h₁⟩
    simpa [h₀, h₁] using halt i hi
  have hT : zeckOdometer (alternating p) (k + 1) = false := by
    apply Bool.eq_false_iff.mpr
    intro ht
    rcases zeckOdometer_apply_eq_true_iff.mp ht with ⟨hs, -⟩ | ⟨-, i, -, hs⟩
    · exact hno (k + 1) hs
    · exact hno i hs
  have hstep := zeckAdicTruncVariation_succ 1 (alternating p) hk
  rw [Function.iterate_one, hT, hbit, hn (k + 1) (by dsimp [k]; omega),
    hn k (by dsimp [k]; omega)] at hstep
  simp at hstep
  omega

-- The hand-computed carry for 17 + 1 = 18 replaces bits 2 and 4 by bit 5, retaining bit 7.
-- This checks all four truncation branches for d = 1, as well as the eventual value.
example : zeckAdicTruncVariation 1 2 oddCylinder = -1 ∧
    zeckAdicTruncVariation 1 3 oddCylinder = -1 ∧
    zeckAdicTruncVariation 1 4 oddCylinder = -2 ∧
    zeckAdicTruncVariation 1 5 oddCylinder = -1 ∧
    zeckAdicTruncVariation 1 6 oddCylinder = -1 ∧
    zeckAdicVariation 1 oddCylinder = -1 := by
  have hpair : 2 ≤ (5 : ℕ) ∧ oddCylinder 5 = false ∧ oddCylinder (5 + 1) = false := by decide
  have hmin (i : ℕ) (hi : i < 5) :
      ¬ (2 ≤ i ∧ oddCylinder i = false ∧ oddCylinder (i + 1) = false) := by
    simp only [oddCylinder, decide_eq_false_iff_not]
    omega
  have hbits (i : ℕ) : zeckOdometer oddCylinder i = decide (i = 5 ∨ i = 7) := by
    rw [Bool.eq_iff_iff, zeckOdometer_apply_eq_true_iff, decide_eq_true_eq]
    constructor
    · rintro (⟨h, hm⟩ | ⟨ht, j, hj, h⟩)
      · left
        by_cases hi : i < 5
        · exact (hmin i hi h).elim
        · by_contra he
          exact hm 5 (by omega) hpair
      · have hj' : 5 ≤ j := by
          by_contra! hj'
          exact hmin j hj' h
        simp only [oddCylinder, decide_eq_true_eq] at ht
        omega
    · rintro (rfl | rfl)
      · exact Or.inl ⟨hpair, hmin⟩
      · exact Or.inr ⟨by decide, 5, by decide, hpair⟩
  have step (k : ℕ) (hk : 1 ≤ k) := zeckAdicTruncVariation_succ 1 oddCylinder hk
  simp only [Function.iterate_one, hbits] at step
  have h2 : zeckAdicTruncVariation 1 2 oddCylinder = -1 := by
    simpa [oddCylinder, zeckAdicTruncVariation_eq_zero_of_le_one 1 oddCylinder le_rfl] using
      step 1 (by decide)
  have h3 : zeckAdicTruncVariation 1 3 oddCylinder = -1 := by
    simpa [oddCylinder, h2] using step 2 (by decide)
  have h4 : zeckAdicTruncVariation 1 4 oddCylinder = -2 := by
    simpa [oddCylinder, h3] using step 3 (by decide)
  have h5 : zeckAdicTruncVariation 1 5 oddCylinder = -1 := by
    simpa [oddCylinder, h4] using step 4 (by decide)
  have htail (i : ℕ) (hi : 5 < i) : zeckOdometer oddCylinder i = oddCylinder i := by
    rw [hbits, Bool.eq_iff_iff]
    simp only [oddCylinder, decide_eq_true_eq]
    omega
  have hstable (k : ℕ) (hk : 5 ≤ k) : zeckAdicTruncVariation 1 k oddCylinder = -1 :=
    (stable_from (by decide) htail k hk).trans h5
  exact ⟨h2, h3, h4, h5, hstable 6 (by decide),
    zeckAdicVariation_eq_of_eventually (eventually_atTop.mpr ⟨5, hstable⟩)⟩

example : zeckAdicVariation 1 oddCylinder = -1 :=
  (zeckAdicVariation_one_of_mem_cylinder_odd oddCylinder_mem (d := 1)
    (by decide) (by decide) (by decide) (fun i hi hid => by
      obtain rfl : i = 1 := by omega
      decide)).1

-- A concrete client of each cylinder-to-stabilization implication.
example : ∃ d, ∀ᶠ k in atTop, zeckAdicTruncVariation 1 k evenCylinder = d :=
  (zeckAdicVariation_one_exists_iff evenCylinder_mem).mpr ⟨1, Or.inl
    ⟨by decide, by decide, fun i hi hi' => by
      obtain rfl : i = 1 := by omega
      decide⟩⟩

example : ∃ d, ∀ᶠ k in atTop, zeckAdicTruncVariation 1 k oddCylinder = d :=
  (zeckAdicVariation_one_exists_iff oddCylinder_mem).mpr ⟨1, Or.inr
    ⟨by decide, by decide, by decide, fun i hi hi' => by
      obtain rfl : i = 1 := by omega
      decide⟩⟩
