/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.NonattackingBishopsAnassas
import Mathlib.Tactic.Ring

/-!
# Anassas below the main diagonal

We verify the closed form in Santos's Theorem 11 against the proved board recurrence. We index
by the number of pieces on or above the diagonal and use Pascal's identity for integer tops,
so the all-below case keeps the alternating binomial coefficients.
-/

namespace MetaMathlibExt

open Finset

private def stirling (m : ℕ) (d : ℤ) : ℤ := extStirlingSecond (m : ℤ) d

private theorem stirling_negative (m : ℕ) {d : ℤ} (hd : d < 0) : stirling m d = 0 := by
  simp [stirling, extStirlingSecond, not_le.mpr hd]

private theorem stirling_above (m : ℕ) {d : ℤ} (hd : (m : ℤ) < d) : stirling m d = 0 := by
  lift d to ℕ using (by omega : 0 ≤ d)
  simp only [stirling, extStirlingSecond_natCast, Int.natCast_eq_zero]
  exact Nat.stirlingSecond_eq_zero_of_lt (by exact_mod_cast hd)

private theorem stirling_step (m : ℕ) (d : ℤ) :
    stirling (m + 1) (d + 1) = (d + 1) * stirling m (d + 1) + stirling m d := by
  by_cases hd : 0 ≤ d
  · lift d to ℕ using hd
    simp only [stirling, ← Nat.cast_succ, extStirlingSecond_natCast,
      Nat.stirlingSecond_succ_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_one, add_comm]
  · rcases eq_or_lt_of_le (show d + 1 ≤ 0 by omega) with h | h
    · have hs : stirling (m + 1) 0 = 0 := by
        have hzero := congrArg (fun n : ℕ => (n : ℤ)) (Nat.stirlingSecond_succ_zero m)
        rw [← extStirlingSecond_natCast] at hzero
        exact hzero
      rw [h, hs, stirling_negative m (by omega : d < 0)]
      simp
    · rw [stirling_negative (m + 1) h, stirling_negative m h,
        stirling_negative m (by omega : d < 0)]
      simp

private def fall (x : ℤ) (j : ℕ) : ℤ := ∏ t ∈ range j, (x + j - t)

private theorem fall_head (x : ℤ) (j : ℕ) :
    fall x (j + 1) = (x + j + 1) * fall x j := by
  simp only [fall, prod_range_succ', Nat.cast_add, Nat.cast_one, Nat.cast_zero, sub_zero]
  rw [mul_comm _ (x + (j + 1))]
  rw [show x + (j + 1) = x + j + 1 by ring]
  congr 1
  apply prod_congr rfl
  intro t _
  ring

private theorem fall_tail (x : ℤ) (j : ℕ) :
    fall x (j + 1) = (x + 1) * fall (x + 1) j := by
  simp only [fall, prod_range_succ, Nat.cast_add, Nat.cast_one]
  rw [show x + (j + 1) - j = x + 1 by ring, mul_comm]
  congr 1
  apply prod_congr rfl
  intro t _
  ring

private theorem fall_step (x : ℤ) (j : ℕ) :
    fall x (j + 1) = fall (x - 1) (j + 1) + (j + 1) * fall x j := by
  rw [fall_head, fall_tail (x - 1), sub_add_cancel]
  ring

private theorem choose_step (a : ℤ) (j : ℕ) :
    (j + 1 : ℤ) * Ring.choose a (j + 1) = (a - j) * Ring.choose a j := by
  simpa [Nat.choose_succ_self_right, nsmul_eq_mul, mul_comm] using
    (Ring.choose_smul_choose a (n := j + 1) (k := j) (Nat.le_succ j))

private theorem choose_step' (a : ℤ) (j : ℕ) :
    (j + 1 : ℤ) * Ring.choose a (j + 1) = a * Ring.choose (a - 1) j := by
  simpa [Nat.choose_one_right, nsmul_eq_mul] using
    (Ring.choose_smul_choose a (n := j + 1) (k := 1) (by omega))

private theorem choose_pascal (a : ℤ) (j : ℕ) :
    Ring.choose a j = Ring.choose (a - 1) j +
      (if j = 0 then 0 else Ring.choose (a - 1) (j - 1)) := by
  cases j with
  | zero => simp
  | succ j =>
    simpa [add_comm] using Ring.choose_succ_succ (a - 1) j

private theorem choose_lower (a : ℤ) (j : ℕ) :
    (j : ℤ) * Ring.choose a j = a * (if j = 0 then 0 else Ring.choose (a - 1) (j - 1)) := by
  cases j with
  | zero => simp
  | succ j => simpa using choose_step' a j

private def weight (p q j : ℕ) : ℤ :=
  Ring.choose ((q : ℤ) - 1) j * ((p + q - j).choose q : ℤ)

private def kernel (m : ℕ) (x : ℤ) (j : ℕ) : ℤ :=
  fall x j * stirling m (x + j + 1)

private def series (m : ℕ) (x : ℤ) (p q : ℕ) : ℤ :=
  ∑ j ∈ range (p + 1), weight p q j * kernel m x j

private theorem kernel_step (m : ℕ) (x : ℤ) (j : ℕ) :
    kernel (m + 1) x j = kernel m (x - 1) j + (x + j + 1) * kernel m x j +
      (if j = 0 then 0 else (j : ℤ) * kernel m x (j - 1)) := by
  simp only [kernel, stirling_step, show x - 1 + (j : ℤ) + 1 = x + j by ring]
  cases j with
  | zero => simp [fall]; ring
  | succ j =>
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, fall_step x j, Nat.cast_succ]
    rw [show x + ((j : ℤ) + 1) = x + j + 1 by ring]
    ring

-- The shifted sum has one apparent extra term. If q > 0 its ordinary binomial
-- is zero; if q = 0 the Stirling column is above the predecessor row.
private theorem weight_kernel_last (m p q : ℕ) (x : ℤ)
    (h : q = 0 → stirling m (x + p + 1) = 0) :
    weight p q (p + 1) * kernel m x p = 0 := by
  by_cases hq : q = 0
  · simp [kernel, h hq]
  · simp [weight, Nat.choose_eq_zero_of_lt (show p + q - (p + 1) < q by omega)]

private theorem series_step (m p q : ℕ) (x : ℤ)
    (h : q = 0 → stirling m (x + p + 1) = 0) :
    series (m + 1) x p q = series m (x - 1) p q +
      ∑ j ∈ range (p + 1),
        ((x + j + 1) * weight p q j + (j + 1) * weight p q (j + 1)) * kernel m x j := by
  classical
  have hshift : (∑ j ∈ range (p + 1),
      weight p q j * (if j = 0 then 0 else (j : ℤ) * kernel m x (j - 1))) =
      ∑ j ∈ range (p + 1), (j + 1 : ℤ) * weight p q (j + 1) * kernel m x j := by
    rw [sum_range_succ', sum_range_succ _ p]
    simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, Nat.cast_add,
      Nat.cast_one, Nat.add_sub_cancel, mul_zero, add_zero]
    have hlast := congrArg (fun z : ℤ => (p + 1 : ℤ) * z) (weight_kernel_last m p q x h)
    simp only [mul_zero, ← mul_assoc] at hlast
    rw [hlast, add_zero]
    apply sum_congr rfl
    intro j _
    ring
  unfold series
  simp only [kernel_step, mul_add, sum_add_distrib, hshift, add_assoc]
  congr 1
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  ring

-- Coefficients of the predecessor Stirling row. Use the same Pascal identity
-- when q = 0 on the right: the top q - 1 is then negative.
private theorem weight_step (p q j : ℕ) (x : ℤ) (hj : j ≤ p + 1) :
    (x + j + 1) * weight (p + 1) (q + 1) j +
        (j + 1) * weight (p + 1) (q + 1) (j + 1) =
      (x + q + 1) * weight p (q + 1) j + (x + 1) * weight (p + 1) q j +
        (if j = 0 then 0 else (x + q + 1) * weight p q (j - 1)) := by
  let n := p + q + 1 - j
  have hn : p + 1 + (q + 1) - j = n + 1 := by dsimp [n]; omega
  have hn' : p + 1 + (q + 1) - (j + 1) = n := by dsimp [n]; omega
  simp only [weight, hn, hn', Nat.choose_succ_succ', Nat.cast_add, Nat.cast_one]
  rw [show p + (q + 1) - j = n by dsimp [n]; omega,
    show p + 1 + q - j = n by dsimp [n]; omega,
    show (q : ℤ) + 1 - 1 = q by ring]
  have hshift : (if j = 0 then (0 : ℤ) else
        (x + q + 1) * (Ring.choose ((q : ℤ) - 1) (j - 1) * ↑((p + q - (j - 1)).choose q))) =
      (x + q + 1) * (if j = 0 then 0 else Ring.choose ((q : ℤ) - 1) (j - 1)) *
        (n.choose q : ℤ) := by
    split_ifs with h
    · ring
    · rw [show p + q - (j - 1) = n by dsimp [n]; omega]
      ring
  rw [hshift]
  calc
    _ = (x + q + 1) * (Ring.choose (q : ℤ) j * ↑(n.choose (q + 1))) +
        (x + j + 1) * Ring.choose (q : ℤ) j * ↑(n.choose q) := by
      rw [← mul_assoc _ (Ring.choose (q : ℤ) (j + 1)), choose_step]
      ring
    _ = _ := by
      have hc := choose_pascal (q : ℤ) j
      have hl := choose_lower (q : ℤ) j
      calc
        _ = (x + q + 1) * (Ring.choose (q : ℤ) j * ↑(n.choose (q + 1))) +
            ((x + 1) * Ring.choose (q : ℤ) j + (j : ℤ) * Ring.choose (q : ℤ) j) *
              ↑(n.choose q) := by ring
        _ = _ := by
          rw [hl, hc]
          ring

private theorem weight_step_zero (p j : ℕ) (x : ℤ) :
    (x + j + 1) * weight p 0 j + (j + 1) * weight p 0 (j + 1) =
      x * weight p 0 j := by
  simp only [weight, Nat.cast_zero, zero_sub, Nat.choose_zero_right, Nat.cast_one, mul_one,
    choose_step]
  ring

private theorem series_zero_below (m q : ℕ) (x : ℤ) :
    series m x 0 q = stirling m (x + 1) := by
  simp [series, weight, kernel, fall]

private theorem series_step_zero (m p : ℕ) (x : ℤ)
    (h : stirling m (x + (p + 1 : ℕ) + 1) = 0) :
    series (m + 1) x (p + 1) 0 = series m (x - 1) (p + 1) 0 + x * series m x p 0 := by
  rw [series_step m (p + 1) 0 x (fun _ => h)]
  simp only [weight_step_zero, mul_assoc, ← mul_sum]
  congr 2
  unfold series
  rw [sum_range_succ _ (p + 1)]
  have hz : stirling m (x + ((p : ℤ) + 1) + 1) = 0 := by
    simpa only [Nat.cast_add, Nat.cast_one] using h
  simp [weight, kernel, hz]

private theorem series_step_succ (m p q : ℕ) (x : ℤ) :
    series (m + 1) x (p + 1) (q + 1) = series m (x - 1) (p + 1) (q + 1) +
      (x + 1) * series m x (p + 1) q + (x + q + 1) * series m x p (q + 1) +
      (x + q + 1) * (x + 1) * series m (x + 1) p q := by
  classical
  rw [series_step m (p + 1) (q + 1) x (by omega)]
  have hterms : (∑ j ∈ range (p + 1 + 1),
      ((x + j + 1) * weight (p + 1) (q + 1) j +
        (j + 1) * weight (p + 1) (q + 1) (j + 1)) * kernel m x j) =
      ∑ j ∈ range (p + 1 + 1),
        ((x + q + 1) * weight p (q + 1) j + (x + 1) * weight (p + 1) q j +
          (if j = 0 then 0 else (x + q + 1) * weight p q (j - 1))) * kernel m x j := by
    apply sum_congr rfl
    intro j hj
    rw [weight_step p q j x (by simpa [mem_range] using Nat.le_of_lt_succ (mem_range.mp hj))]
  rw [hterms]
  simp only [add_mul (_ + _) (ite _ _ _), add_mul (_ * _) (_ * _), sum_add_distrib]
  have hfactor (a : ℤ) (r s : ℕ) :
      (∑ j ∈ range (p + 1 + 1), a * weight r s j * kernel m x j) =
        a * ∑ j ∈ range (p + 1 + 1), weight r s j * kernel m x j := by
    rw [mul_sum]
    simp only [mul_assoc]
  rw [hfactor, hfactor]
  have hshort : (∑ j ∈ range (p + 1 + 1), weight p (q + 1) j * kernel m x j) =
      series m x p (q + 1) := by
    rw [sum_range_succ _ (p + 1)]
    simp [series, weight, Nat.choose_eq_zero_of_lt (show p + (q + 1) - (p + 1) < q + 1 by omega)]
  have hshift : (∑ j ∈ range (p + 1 + 1),
      (if j = 0 then 0 else (x + q + 1) * weight p q (j - 1)) * kernel m x j) =
      (x + q + 1) * (x + 1) * series m (x + 1) p q := by
    unfold series
    rw [sum_range_succ', mul_sum]
    simp only [ite_true, zero_mul, add_zero, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false,
      ite_false, Nat.add_sub_cancel]
    apply sum_congr rfl
    intro j _
    simp only [kernel, fall_tail, Nat.cast_add, Nat.cast_one,
      show x + ((j : ℤ) + 1) + 1 = (x + 1) + j + 1 by ring]
    ring
  rw [hshort, hshift]
  change _ + ((x + q + 1) * series m x p (q + 1) + (x + 1) * series m x (p + 1) q +
    (x + q + 1) * (x + 1) * series m (x + 1) p q) = _
  ring

-- Only the count of marked squares is used here, not the geometry of the board.
private theorem anassasBelow_zero_of_lt {m k p : ℕ} (h : k < p) : anassasBelow m k p = 0 := by
  unfold anassasBelow
  rw [card_eq_zero]
  apply eq_empty_iff_forall_notMem.mpr
  intro s hs
  obtain ⟨hs, hmarked⟩ := mem_filter.mp hs
  have hcard := (mem_powersetCard.mp (mem_filter.mp hs).1).2
  exact (not_le_of_gt h) (hmarked ▸ hcard ▸ card_filter_le _ _)

private theorem series_empty (p q : ℕ) (h : 0 < p + q) :
    series 1 (-(p : ℤ) - q) p q = 0 := by
  apply sum_eq_zero
  intro j hj
  have hj' : j ≤ p := by simpa using Nat.le_of_lt_succ (mem_range.mp hj)
  have hd : -(p : ℤ) - q + j + 1 ≤ 1 := by omega
  rcases lt_or_eq_of_le hd with hd | hd
  · have hs : stirling 1 (-(p : ℤ) - q + j + 1) = 0 := by
      by_cases hneg : -(p : ℤ) - q + j + 1 < 0
      · exact stirling_negative 1 hneg
      · rw [show -(p : ℤ) - q + j + 1 = 0 by omega]
        decide
    simp [kernel, hs]
  · have hq : q = 0 := by omega
    have hjp : j = p := by omega
    subst q
    subst j
    have hp : 0 < p := by omega
    have hz : fall (-(p : ℤ) - ↑(0 : ℕ)) p = 0 := by
      apply prod_eq_zero (i := 0) (mem_range.mpr hp)
      simp
    simp only [kernel, hz, zero_mul, mul_zero]

private theorem series_one (m : ℕ) :
    series (m + 1) ((m : ℤ) - 1) 1 0 = stirling m ((m : ℤ) - 1) := by
  have hself : stirling (m + 1) (↑(m + 1) : ℤ) = 1 := by
    rw [stirling, extStirlingSecond_natCast, Nat.stirlingSecond_self, Nat.cast_one]
  have hprev : stirling m (↑m : ℤ) = 1 := by
    rw [stirling, extStirlingSecond_natCast, Nat.stirlingSecond_self, Nat.cast_one]
  have hstep := stirling_step m ((m : ℤ) - 1)
  rw [sub_add_cancel, hprev, mul_one] at hstep
  unfold series
  rw [sum_range_succ _ 1]
  simp only [sum_range_one, weight, kernel, fall, prod_range_zero, prod_range_one, Nat.cast_zero,
    Nat.cast_one, sub_zero, add_zero, zero_sub, Ring.choose_zero_right, Ring.choose_one_right,
    Nat.choose_zero_right, mul_one, one_mul, sub_add_cancel]
  rw [← Nat.cast_succ, hself, hstep]
  ring

private theorem count_eq_series (m p q : ℕ) :
    (anassasBelow m (p + q) p : ℤ) = series (m + 1) ((m : ℤ) - p - q) p q := by
  induction m generalizing p q with
  | zero =>
    cases p with
    | zero =>
      rw [series_zero_below]
      simpa only [stirling, Nat.zero_add, Nat.cast_zero, sub_zero, Nat.cast_inj] using
        (anassasBelow_recurrence 0 q 0).2.2.2.2
    | succ p =>
      rw [(anassasBelow_recurrence 0 (p + 1 + q) (p + 1)).2.1,
        ite_eq_right (by omega), Nat.cast_zero]
      exact (series_empty (p + 1) q (by omega)).symm
  | succ m ih =>
    cases p with
    | zero =>
      rw [series_zero_below]
      simpa only [stirling, Nat.zero_add, Nat.cast_zero, sub_zero, Nat.cast_inj] using
        (anassasBelow_recurrence (m + 1) q 0).2.2.2.2
    | succ p =>
      cases q with
      | zero =>
        cases p with
        | zero =>
          have h := (anassasBelow_recurrence (m + 1) 0 1).2.2.2.1
          simp only [Nat.one_ne_zero, ite_false, ite_true, zero_add] at h
          rw [Nat.add_zero, h]
          simpa only [stirling, Nat.zero_add, Nat.cast_one, Nat.cast_zero, sub_zero] using
            (series_one (m + 1)).symm
        | succ p =>
          let x : ℤ := (m : ℤ) - p - 1
          have hx : ((m + 1 : ℕ) : ℤ) - ↑(p + 1 + 1 : ℕ) - ↑(0 : ℕ) = x := by
            dsimp [x]; ring
          rw [hx, series_step_zero (m + 1) (p + 1) x]
          · rw [Nat.add_zero]
            have hz₁ := anassasBelow_zero_of_lt (m := m) (k := p + 1) (p := p + 2) (by omega)
            have hz₂ := anassasBelow_zero_of_lt (m := m) (k := p) (p := p + 1) (by omega)
            have hr := (anassasBelow_recurrence m p (p + 1)).1
            rw [hz₁, hz₂] at hr
            simp only [Nat.cast_zero, mul_zero, add_zero] at hr
            rw [hr]
            have he (r : ℕ) := ih r 0
            simp only [Nat.add_zero, Nat.cast_zero, sub_zero] at he
            rw [he (p + 2), he (p + 1)]
            dsimp [x]
            ring_nf
          · apply stirling_above
            dsimp [x]
            omega
      | succ q =>
        let x : ℤ := (m : ℤ) - p - q - 1
        have hx : ((m + 1 : ℕ) : ℤ) - ↑(p + 1 : ℕ) - ↑(q + 1 : ℕ) = x := by
          dsimp [x]; ring
        rw [hx, series_step_succ (m + 1) p q x]
        have hr := (anassasBelow_recurrence m (p + q) p).1
        rw [show p + q + 2 = p + 1 + (q + 1) by omega,
          show p + q + 1 = p + 1 + q by omega] at hr
        rw [hr, ih (p + 1) (q + 1), ih (p + 1) q,
          show p + 1 + q = p + (q + 1) by omega, ih p (q + 1), ih p q]
        dsimp [x]
        ring_nf

/-- **Sum formula for anassas below the diagonal.** Let $A(m, k, p)$ be the number of
nonattacking placements of $k$ anassas on the square board $\{1, \dots, m\}^2$ with exactly $p$
of them strictly below the main diagonal, and let ${n \brace j}$ be Knuth's extended Stirling
numbers of the second kind. For natural numbers $m$, $k$, $p$ with $p \le k$,
$$A(m, k, p) = \sum_{j=0}^{p} (m-k+j)_j \binom{k-p-1}{j} \binom{k-j}{k-p}
{m+1 \brace m-k+j+1}$$
in the integers, where $(x)_j = x(x-1)\cdots(x-j+1)$ is the falling factorial and
$\binom{k-p-1}{j}$ is the generalized binomial coefficient, so that $\binom{-1}{j} = (-1)^j$.

Source: Eder G. Santos, *Counting Nonattacking Chess Piece Placements: Bishops and Anassas*,
Journal of Integer Sequences 28 (2025), Article 25.8.6, Theorem 11 (`jis-2025-25.8.6-thm-11`). -/
public theorem anassasBelow_eq_sum (m k p : ℕ) (hp : p ≤ k) :
    (anassasBelow m k p : ℤ) =
      ∑ j ∈ range (p + 1),
        (∏ t ∈ range j, ((m : ℤ) - k + j - t)) * Ring.choose ((k : ℤ) - p - 1) j *
          ((k - j).choose (k - p) : ℤ) * extStirlingSecond (m + 1 : ℕ) ((m : ℤ) - k + j + 1) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hp
  rw [count_eq_series]
  apply sum_congr rfl
  intro j _
  simp only [weight, kernel, fall, stirling, Nat.add_sub_cancel_left, Nat.cast_add]
  rw [show (p : ℤ) + q - p = q by ring, show (m : ℤ) - ((p : ℤ) + q) = m - p - q by ring]
  ring

end MetaMathlibExt
