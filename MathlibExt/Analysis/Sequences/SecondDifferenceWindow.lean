/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Sharp increment bounds from asymmetric second differences

Starting at the increment of interest, the upper second-difference bound controls how
fast increments can fall going left, and the lower bound does the same going right.
Summing over a window gives a necessary inequality. To realize a nonnegative increment,
use the two linear lower profiles clipped at zero. The two sides need not have the same
length, and either bound on the rate of change can be zero.
-/

public section

namespace MathlibExt.Analysis.Sequences

/-- If the centered second differences of a two-sided real sequence lie in `[-B, A]`,
then the increment at `k` times the number of steps in the window from `k - m` to
`k + n + 1` is at most the net change across the window plus the two triangular costs. -/
theorem second_difference_window_bound (f : ℤ → ℝ) (A B : ℝ)
    (h : ∀ i, -B ≤ f (i + 1) - 2 * f i + f (i - 1) ∧ f (i + 1) - 2 * f i + f (i - 1) ≤ A)
    (k : ℤ) (m n : ℕ) :
    ((m : ℝ) + n + 1) * (f (k + 1) - f k) ≤ f (k + n + 1) - f (k - m) +
      A * m * (m + 1 : ℝ) / 2 + B * n * (n + 1 : ℝ) / 2 := by
  let v := f (k + 1) - f k
  have left (i : ℕ) : v - A * i ≤ f (k - i + 1) - f (k - i) ∧
      i * v - A * i * (i + 1 : ℝ) / 2 ≤ f k - f (k - i) := by
    induction i with
    | zero => simp [v]
    | succ i ih =>
      push_cast
      rw [show k - ((i : ℤ) + 1) + 1 = k - i by omega,
        show k - ((i : ℤ) + 1) = k - i - 1 by omega]
      constructor <;> linarith only [ih.1, ih.2, (h (k - i)).2]
  have right (i : ℕ) : v - B * i ≤ f (k + i + 1) - f (k + i) ∧
      i * v - B * i * (i + 1 : ℝ) / 2 ≤ f (k + i + 1) - f (k + 1) := by
    induction i with
    | zero => simp [v]
    | succ i ih =>
      push_cast
      rw [← add_assoc k (i : ℤ) 1]
      have hi := (h (k + i + 1)).1
      rw [add_sub_cancel_right] at hi
      constructor <;> linarith only [ih.1, ih.2, hi]
  have hl := (left m).2
  have hr := (right n).2
  unfold v at hl hr
  linarith only [hl, hr]

private noncomputable def tailArea (v c : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, max 0 (v - c * (i + 1 : ℝ))

private theorem tail_succ (v c : ℝ) (n : ℕ) :
    tailArea v c (n + 1) = tailArea v c n + max 0 (v - c * (n + 1 : ℝ)) :=
  Finset.sum_range_succ _ _

-- The clipped sum is the unclipped sum over a possibly shorter window.
private theorem tail_window (v c : ℝ) (hc : 0 ≤ c) (n : ℕ) :
    ∃ j : ℕ, tailArea v c n = j * v - c * j * (j + 1 : ℝ) / 2 := by
  have aux (i : ℕ) : 0 ≤ v - c * i → tailArea v c i = i * v - c * i * (i + 1 : ℝ) / 2 := by
    induction i with
    | zero => simp [tailArea]
    | succ i ih =>
      intro hi
      push_cast at hi ⊢
      rw [tail_succ, max_eq_right hi, ih (by linarith)]
      ring
  induction n with
  | zero => exact ⟨0, by simp [tailArea]⟩
  | succ n ih =>
    by_cases hn : 0 ≤ v - c * (n + 1 : ℝ)
    · exact ⟨n + 1, aux _ (by push_cast; exact hn)⟩
    · rw [tail_succ, max_eq_left (le_of_not_ge hn), add_zero]
      exact ih

private theorem step_drop (v c : ℝ) (hc : 0 ≤ c) (n : ℕ) :
    0 ≤ max 0 (v - c * n) - max 0 (v - c * (n + 1 : ℝ)) ∧
      max 0 (v - c * n) - max 0 (v - c * (n + 1 : ℝ)) ≤ c := by
  constructor
  · exact sub_nonneg.mpr (max_le_max_left _ (by linarith))
  · rw [sub_le_iff_le_add]
    exact max_le (add_nonneg hc (le_max_left _ _))
      (by linarith [le_max_right (0 : ℝ) (v - c * (n + 1 : ℝ))])

/-- For nonnegative `A`, `B` and `v`, a real sequence indexed by all integers with values
in `[0, W]`, centered second differences in `[-B, A]` and `f 1 - f 0 = v` exists if and
only if `(m + n + 1) v ≤ W + A m(m + 1)/2 + B n(n + 1)/2` for every pair of nonnegative
integer lengths `m, n`. The two lengths can be chosen independently. -/
theorem exists_increment_iff_windows (W A B v : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hv : 0 ≤ v) :
    (∃ f : ℤ → ℝ, (∀ i, 0 ≤ f i ∧ f i ≤ W) ∧
      (∀ i, -B ≤ f (i + 1) - 2 * f i + f (i - 1) ∧ f (i + 1) - 2 * f i + f (i - 1) ≤ A) ∧
      f 1 - f 0 = v) ↔
    ∀ m n : ℕ, ((m : ℝ) + n + 1) * v ≤ W + A * m * (m + 1 : ℝ) / 2 + B * n * (n + 1 : ℝ) / 2 := by
  constructor
  · rintro ⟨f, hf, h, rfl⟩ m n
    have hw := second_difference_window_bound f A B h 0 m n
    rw [zero_add (1 : ℤ)] at hw
    linarith only [hw, (hf (0 + n + 1)).2, (hf (0 - m)).1]
  · intro h
    have fit (m n : ℕ) : tailArea v A m + v + tailArea v B n ≤ W := by
      obtain ⟨i, hi⟩ := tail_window v A hA m
      obtain ⟨j, hj⟩ := tail_window v B hB n
      rw [hi, hj]
      linarith only [h i j]
    have nn (c : ℝ) (n : ℕ) : 0 ≤ tailArea v c n :=
      Finset.sum_nonneg fun _ _ => le_max_left _ _
    let a := sSup (Set.range (tailArea v A))
    have bound : BddAbove (Set.range (tailArea v A)) := by
      refine ⟨W, ?_⟩
      rintro _ ⟨m, rfl⟩
      linarith only [fit m 0, hv, nn B 0]
    have hl (m : ℕ) : tailArea v A m ≤ a := le_csSup bound ⟨m, rfl⟩
    have hr (n : ℕ) : a + v + tailArea v B n ≤ W := by
      have ha : a ≤ W - tailArea v B n - v := by
        refine csSup_le (Set.range_nonempty _) ?_
        rintro _ ⟨m, rfl⟩
        linarith only [fit m n]
      linarith only [ha]
    let f (i : ℤ) := if i ≤ 0 then a - tailArea v A (-i).toNat
      else a + v + tailArea v B (i - 1).toNat
    have fl (i : ℕ) : f (-(i : ℤ)) = a - tailArea v A i := by simp [f]
    have fr (i : ℕ) : f (i + 1 : ℤ) = a + v + tailArea v B i := by
      simp [f, show ¬(i : ℤ) + 1 ≤ 0 by omega]
    have center : f 1 - f 0 = v := by simp [f, tailArea]
    have dl (i : ℕ) : f (-(i : ℤ) + 1) - f (-i) = max 0 (v - A * i) := by
      cases i with
      | zero => simpa [max_eq_right hv] using center
      | succ i =>
        rw [show -((i + 1 : ℕ) : ℤ) + 1 = -(i : ℤ) by omega, fl, fl, tail_succ]
        push_cast
        linarith
    have dr (i : ℕ) : f (i + 1 : ℤ) - f i = max 0 (v - B * i) := by
      cases i with
      | zero => simpa [max_eq_right hv] using center
      | succ i =>
        rw [fr, tail_succ, Nat.cast_succ, fr]
        push_cast
        linarith
    refine ⟨f, ?_, ?_, center⟩
    · intro i
      unfold f
      split
      · constructor <;> linarith only [hl (-i).toNat, hr 0, nn A (-i).toNat, hv, nn B 0]
      · exact ⟨by linarith only [nn A 0, hl 0, hv, nn B (i - 1).toNat], hr _⟩
    · intro i
      rcases le_or_gt i 0 with hi | hi
      · obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = -(n : ℤ) := ⟨(-i).toNat, by omega⟩
        have prev := dl (n + 1)
        rw [show -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) by omega,
          show -((n + 1 : ℕ) : ℤ) = -(n : ℤ) - 1 by omega] at prev
        push_cast at prev
        obtain ⟨hmin, hmax⟩ := step_drop v A hA n
        constructor <;> linarith only [prev, dl n, hmin, hmax, hB]
      · obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = (n : ℤ) + 1 := ⟨(i - 1).toNat, by omega⟩
        have next := dr (n + 1)
        push_cast at next
        rw [add_sub_cancel_right]
        obtain ⟨hmin, hmax⟩ := step_drop v B hB n
        constructor <;> linarith only [next, dr n, hmin, hmax, hA]

end MathlibExt.Analysis.Sequences
