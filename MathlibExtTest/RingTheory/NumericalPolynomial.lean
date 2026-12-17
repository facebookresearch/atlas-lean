/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.NumericalPolynomial
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin

/-!
# Tests for numerical polynomials

* `n ↦ n • b` is a numerical polynomial, and so is every function that is constant from some
  integer on.
* `n ↦ 2 ^ n.toNat` with values in `ℤ` is not. The `(r + 1)`-st forward difference of
  `n ↦ ∑ i ≤ r, Ring.choose n i • b i` vanishes, while every forward difference of this function
  is the function itself on the nonnegative integers.
-/

namespace MathlibExtTest.RingTheory.NumericalPolynomial

open MathlibExt.RingTheory.NumericalPolynomial

example {B : Type*} [AddCommGroup B] (b : B) : IsNumericalPolynomial fun n : ℤ => n • b :=
  ⟨1, ![0, b], 0, fun n _ => by simp [Fin.sum_univ_two]⟩

example {B : Type*} [AddCommGroup B] (f : ℤ → B) (c : B) (N : ℤ) (h : ∀ n ≥ N, f n = c) :
    IsNumericalPolynomial f :=
  ⟨0, fun _ => c, N, fun n hn => by simp [h n hn]⟩

/-- The forward difference `n ↦ f (n + 1) - f n`. -/
private def forwardDiff {B : Type*} [AddCommGroup B] (f : ℤ → B) (n : ℤ) : B := f (n + 1) - f n

/-- The forward difference of `n ↦ ∑ i ≤ r, Ring.choose n i • b i` drops the first coefficient. -/
private theorem forwardDiff_sum_choose {B : Type*} [AddCommGroup B] (r : ℕ) (b : Fin (r + 1) → B) :
    forwardDiff (fun n : ℤ => ∑ i : Fin (r + 1), Ring.choose n i • b i) =
      fun n => ∑ i : Fin r, Ring.choose n i • b i.succ := by
  funext n
  simp only [forwardDiff]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.val_zero, Ring.choose_zero_right, Fin.val_succ, Ring.choose_succ_succ, add_smul]
  rw [Finset.sum_add_distrib]
  abel

private theorem iterate_forwardDiff_sum_choose {B : Type*} [AddCommGroup B] (r : ℕ)
    (b : Fin (r + 1) → B) :
    forwardDiff^[r + 1] (fun n : ℤ => ∑ i : Fin (r + 1), Ring.choose n i • b i) = 0 := by
  induction r with
  | zero =>
    rw [Function.iterate_one, forwardDiff_sum_choose]
    funext n
    simp
  | succ r ih => rw [Function.iterate_succ_apply, forwardDiff_sum_choose, ih]

/-- Functions that agree from `N` on have forward differences that agree from `N` on. -/
private theorem iterate_forwardDiff_eq {B : Type*} [AddCommGroup B] {f g : ℤ → B} {N : ℤ}
    (h : ∀ n ≥ N, f n = g n) (k : ℕ) : ∀ n ≥ N, forwardDiff^[k] f n = forwardDiff^[k] g n := by
  induction k generalizing f g with
  | zero => exact h
  | succ k ih =>
    simp only [Function.iterate_succ_apply]
    exact ih fun n hn => by simp only [forwardDiff, h n hn, h (n + 1) (by omega)]

example : ¬ IsNumericalPolynomial fun n : ℤ => (2 : ℤ) ^ n.toNat := by
  rintro ⟨r, b, N, h⟩
  set f : ℤ → ℤ := fun n => 2 ^ n.toNat
  have hdiff : ∀ k, ∀ n ≥ (0 : ℤ), forwardDiff^[k] f n = f n := by
    intro k
    induction k with
    | zero => intro n _; rfl
    | succ k ih =>
      intro n hn
      rw [Function.iterate_succ_apply, iterate_forwardDiff_eq (g := f) (N := 0) (fun m hm => ?_)
        k n hn, ih n hn]
      simp only [forwardDiff, f]
      rw [Int.toNat_add hm zero_le_one, Int.toNat_one, pow_succ]
      ring
  have h1 := iterate_forwardDiff_eq (k := r + 1) h (max N 0) (le_max_left _ _)
  rw [iterate_forwardDiff_sum_choose, hdiff (r + 1) _ (le_max_right _ _)] at h1
  exact absurd h1 (pow_ne_zero _ two_ne_zero)

end MathlibExtTest.RingTheory.NumericalPolynomial
