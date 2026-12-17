/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.SmoothTerminalCapacity
-- Use the empty-length value for plateaus and their finite-word characterization.
import all MathlibExt.Combinatorics.Enumerative.SmoothPlateauAreaDist
import Mathlib.Tactic.LinearCombination

/-!
# The capacity series for a smooth word ending at its maximum

Going up one terminal height contributes one factor. In its denominator the constant term
is one, the linear term records repeating the maximum, and the remaining series records a
nonempty gap below it. At height one the gap term is absent. See [Mansour and Shattuck,
Lemma 9, p. 20](https://math.colgate.edu/~integers/z5/z5.pdf#page=20).
-/

namespace MetaMathlibExt.SmoothTerminalSeries

open Finset LaurentPolynomial PowerSeries

private noncomputable abbrev S (i : ℕ) : PowerSeries (LaurentPolynomial ℤ) :=
  PowerSeries.mk fun n => Polynomial.toLaurent (smoothMaxEndCapacityDist n i)

private noncomputable abbrev gap (j : ℕ) : PowerSeries (LaurentPolynomial ℤ) :=
  PowerSeries.mk fun m => T (((j + 1) * m : ℕ) : ℤ) *
    invert (Polynomial.toLaurent (smoothPlateauAreaDist m j))

private noncomputable abbrev denom (j : ℕ) := 1 - X - X * gap j

private lemma short {n i : ℕ} (hi : n < i) : coeff n (S i) = 0 := by
  have hempty : wordsBoundedBy (wordsEndingIn (smoothWords n) i) i = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr; intro w hw
    obtain ⟨⟨hw, k, _, hk⟩, _⟩ := (show
      (w ∈ smoothWords n ∧ ∃ k : Fin n, k.val + 1 = n ∧ w k = i) ∧ ∀ k, w k ≤ i from
      by simpa only [wordsBoundedBy, wordsEndingIn, mem_filter] using hw)
    have hb := (mem_Icc.mp (Fintype.mem_piFinset.mp (mem_filter.mp hw).1 k)).2
    omega
  simp [S, smoothMaxEndCapacityDist, hempty, capacityDist]

private lemma diagonal (i : ℕ) (hi : 1 ≤ i) : coeff i (S i) = 1 := by
  simp [S, (smoothCapacityDist_boundary i hi).2.1]

private lemma no_height : gap 0 = 0 := by
  ext m
  have he : SmoothPlateauAreaDist.plateauWords m 0 = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr; intro w hw
    obtain ⟨v, _, k, _, _⟩ := SmoothPlateauAreaDist.mem_plateauWords.mp hw
    have h := v.bounds k; omega
  simp [gap, SmoothPlateauAreaDist.dist_eq_sum, he]

private lemma product_coeff (j n : ℕ) : coeff n (gap j * S (j + 1)) =
    ∑ m ∈ Icc 1 (n - (j + 1)), T ((m * (j + 1) : ℕ) : ℤ) *
      Polynomial.toLaurent (smoothMaxEndCapacityDist (n - m) (j + 1)) *
      invert (Polynomial.toLaurent (smoothPlateauAreaDist m j)) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have sub : Icc 1 (n - (j + 1)) ⊆ range (n + 1) := by
    intro m hm; simp only [mem_Icc, mem_range] at *; omega
  rw [← sum_subset sub (fun m hm hout => ?_)]
  · apply sum_congr rfl; intro m _
    simp only [gap, S, coeff_mk, Nat.mul_comm (j + 1) m]; ring
  · by_cases hz : m = 0
    · subst m; simp [gap, plateau_zero]
    · rw [short (by simp only [mem_Icc] at hout; omega : n - m < j + 1), mul_zero]

private lemma advance (j : ℕ) (hj : 1 ≤ j) : S (j + 1) = X * S j * invOfUnit (denom j) 1 := by
  have hsum : S (j + 1) = X * S j + X * S (j + 1) + X * (gap j * S (j + 1)) := by
    apply PowerSeries.ext; intro k
    cases k with
    | zero => simp only [map_add, coeff_zero_X_mul, add_zero, short (Nat.zero_lt_succ _)]
    | succ n =>
      simp only [map_add, coeff_succ_X_mul, product_coeff]
      rcases lt_trichotomy n j with h | rfl | h
      · rw [short (by omega : n + 1 < j + 1), short h, short (by omega : n < j + 1)]
        simp [Nat.sub_eq_zero_of_le (by omega : n ≤ j + 1)]
      · rw [diagonal _ (by omega), diagonal _ hj, short (Nat.lt_succ_self _)]
        simp
      · have eq := smoothMaxEndCapacityDist_recurrence (n + 1) (j + 1) (by omega) (by omega)
        simpa only [S, coeff_mk, Nat.add_sub_cancel, Nat.succ_sub_succ_eq_sub, Nat.sub_zero,
          show n - j - 1 = n - (j + 1) by omega, show ∀ m, n + 1 - m - 1 = n - m by omega,
          add_comm (Polynomial.toLaurent (smoothMaxEndCapacityDist n (j + 1)))] using eq
  have hmul : S (j + 1) * denom j = X * S j := by dsimp only [denom]; linear_combination hsum
  calc S (j + 1) = S (j + 1) * (denom j * invOfUnit (denom j) 1) := by
        rw [mul_invOfUnit _ _ (by simp [denom]), mul_one]
    _ = _ := by rw [← mul_assoc, hmul]

private lemma height_one : S 1 = X * invOfUnit (denom 0) 1 := by
  have hmul : S 1 * denom 0 = X := by
    rw [show denom 0 = 1 - X by simp [denom, no_height], mul_sub, mul_one, mul_comm (S 1) X]
    apply PowerSeries.ext; intro k
    cases k with
    | zero => rw [map_sub, short (by decide : 0 < 1), coeff_zero_X_mul, sub_zero, coeff_zero_X]
    | succ n =>
      rw [map_sub, coeff_succ_X_mul]
      have h (a : ℕ) : coeff (a + 1) (S 1) = 1 := by
        simp [S, (smoothCapacityDist_boundary (a + 1) (by omega)).2.2.1]
      cases n <;> simp [h, coeff_X, short (by decide : 0 < 1)]
  calc S 1 = S 1 * (denom 0 * invOfUnit (denom 0) 1) := by
        rw [mul_invOfUnit _ _ (by simp [denom]), mul_one]
    _ = _ := by rw [← mul_assoc, hmul]

end MetaMathlibExt.SmoothTerminalSeries

namespace MetaMathlibExt

open Polynomial LaurentPolynomial SmoothTerminalSeries in
/-- **Generating function of smooth words ending in their largest letter.** For $i \ge 1$, let
$s(n, i; q)$ be the capacity distribution of the smooth words of length $n$ that end in $i$ and
have largest letter $i$, and let $t(m, j; q)$ be the area distribution (the area of a word is the
sum of its letters) of the words of length $m$ over $\{1, \dots, j\}$ that begin and end with $j$
and whose adjacent letters differ by at most $1$. In the ring of formal power series in $x$ over
the Laurent polynomials $\mathbb{Z}[q, q^{-1}]$,
$$
\sum_{n \ge 0} s(n, i; q)\, x^n = x^i \prod_{j=0}^{i-1}
\Bigl(1 - x - x \sum_{m \ge 0} q^{(j+1)m}\, t(m, j; 1/q)\, x^m\Bigr)^{-1}.
$$

The factor for $j = 0$ is $(1 - x)^{-1}$, since $t(m, 0; q) = 0$ for every $m$.

Source: Toufik Mansour and Mark Shattuck, *Enumeration of Catalan and Smooth Words According
to Capacity*, INTEGERS 25 (2025), Article A5, Lemma 9 (`integers-2025-A5-lem-9`). -/
public theorem smoothMaxEndCapacityDist_genFun (i : ℕ) (hi : 1 ≤ i) :
    PowerSeries.mk (fun n => toLaurent (smoothMaxEndCapacityDist n i)) =
      PowerSeries.X ^ i * ∏ j ∈ Finset.range i,
        PowerSeries.invOfUnit (1 - PowerSeries.X - PowerSeries.X * PowerSeries.mk fun m =>
          T (((j + 1) * m : ℕ) : ℤ) * invert (toLaurent (smoothPlateauAreaDist m j))) 1 := by
  change S i = PowerSeries.X ^ i * ∏ j ∈ Finset.range i, PowerSeries.invOfUnit (denom j) 1
  induction i, hi using Nat.le_induction with
  | base => simpa using height_one
  | succ i hi ih => rw [advance i hi, ih, Finset.prod_range_succ, pow_succ']; ring

end MetaMathlibExt
