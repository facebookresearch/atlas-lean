/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.JosephusFunction
public import MathlibExt.Combinatorics.MaximumNimJosephus
public import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Nat.Find

/-! # The Josephus survivor from the zero orbit of the Maximum Nim map

The threshold-crossing formula of Takahashi, Manabe, and Miyadera (Theorem 3) follows
from Euler's recurrence directly. Between successive thresholds the Maximum Nim map
adds a constant, so the first crossing recovers the one-based remainder in the recurrence.
-/

namespace MetaMathlibExt

/-- **Josephus survivor via iteration from zero.** Let $k \ge 2$ and $n \ge 1$ be natural
numbers, let $h_k(x) = x + \lfloor x/(k-1) \rfloor + 1$ for natural numbers $x$, and write
$h_k^p$ for the $p$-th iterate of $h_k$. Then there is a natural number $p \ge 1$ with
$h_k^{p-1}(0) < n(k-1) \le h_k^p(0)$ and $J_k(n) = nk - h_k^p(0)$, where $J_k$ is the Josephus
function for elimination step $k$.

Source: Shoei Takahashi, Hikaru Manabe, Ryohei Miyadera, *Maximum Nim and the Josephus Problem*,
        INTEGERS 24 (2024), Article G5, Theorem 3 (`integers-2024-G5-thm-3`). -/
public theorem josephus_eq_mul_sub_iterate_maximumNimH_zero (k n : ℕ)
    (hk : 2 ≤ k) (hn : 1 ≤ n) :
    ∃ p, 1 ≤ p ∧
      Nat.iterate (maximumNimH k) (p - 1) 0 < n * (k - 1) ∧
      n * (k - 1) ≤ Nat.iterate (maximumNimH k) p 0 ∧
      josephus k n = n * k - Nat.iterate (maximumNimH k) p 0 := by
  let d := k - 1
  let a (i : ℕ) := Nat.iterate (maximumNimH k) i 0
  have hd : 0 < d := by omega
  have hdk : d + 1 = k := by omega
  have step (i : ℕ) : a (i + 1) = a i + a i / d + 1 := by
    simp only [a, Function.iterate_succ_apply', maximumNimH, d]
  have growth (i : ℕ) : i ≤ a i := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i hi =>
      rw [step]
      exact (Nat.succ_le_succ hi).trans (Nat.succ_le_succ (Nat.le_add_right _ _))
  have mono : Monotone a := monotone_nat_of_le_succ fun i => by
    rw [step]
    exact (Nat.le_add_right _ _).trans (Nat.le_succ _)
  let hit (m : ℕ) : ∃ i, m * d ≤ a i := ⟨m * d, growth _⟩
  let cross (m : ℕ) := Nat.find (hit m)
  have reaches (m : ℕ) : m * d ≤ a (cross m) := Nat.find_spec (hit m)
  have below {m i : ℕ} (hi : i < cross m) : a i < m * d :=
    Nat.lt_of_not_ge (Nat.find_min (hit m) hi)
  have cross_pos (m : ℕ) (hm : 1 ≤ m) : 0 < cross m := by
    have ht : 0 < m * d := Nat.mul_pos hm hd
    by_contra! h
    have h0 : cross m = 0 := Nat.eq_zero_of_le_zero h
    have hh := reaches m
    rw [h0] at hh
    exact (Nat.not_le_of_lt ht) hh
  have pred_below (m : ℕ) (hm : 1 ≤ m) : a (cross m - 1) < m * d :=
    below (by have := cross_pos m hm; omega)
  have prod (m : ℕ) : m * d + m = m * k := by
    rw [← Nat.mul_succ, show d.succ = k from hdk]
  -- In the band between adjacent thresholds, each step adds the new circle size.
  have band_step {m i : ℕ} (hl : m * d ≤ a i) (hu : a i < (m + 1) * d) :
      a (i + 1) = a i + (m + 1) := by
    have hlo := (Nat.le_div_iff_mul_le hd).2 hl
    have hup := (Nat.div_lt_iff_lt_mul hd).2 hu
    rw [step, show a i / d = m by omega, Nat.add_assoc]
  -- Use an additive invariant so no truncation is needed in the inductive step.
  have invariant (m : ℕ) (hm : 1 ≤ m) : a (cross m) + josephus k m = m * k := by
    induction m, hm using Nat.le_induction with
    | base =>
      have hp := cross_pos 1 (by decide)
      have hb : a (cross 1 - 1) < d := by simpa using pred_below 1 (by decide)
      have he := step (cross 1 - 1)
      rw [Nat.sub_add_cancel hp, Nat.div_eq_of_lt hb, Nat.add_zero] at he
      have hr : d ≤ a (cross 1) := by simpa using reaches 1
      rw [josephus_one k hk, Nat.one_mul]
      omega
    | succ m hm ih =>
      let p := cross m
      let q := cross (m + 1)
      change a p + josephus k m = m * k at ih
      change a q + josephus k (m + 1) = (m + 1) * k
      have hpq : p ≤ q := Nat.find_min' (hit m) <| calc
        m * d ≤ (m + 1) * d := Nat.mul_le_mul_right _ (Nat.le_succ _)
        _ ≤ a q := reaches (m + 1)
      rw [josephus_succ k m hk hm]
      by_cases h : (m + 1) * d ≤ a p
      · -- The same iterate crosses both thresholds, so the remainder does not wrap.
        have hqp : q ≤ p := Nat.find_min' (hit (m + 1)) h
        have hsum : josephus k m + k ≤ m + 1 := by
          rw [Nat.succ_mul] at h
          have hmprod := prod m
          omega
        rw [← Nat.le_antisymm hpq hqp, Nat.mod_eq_of_lt (by omega : _ < m + 1),
          Nat.succ_mul]
        omega
      · -- Each iterate from p up to (but excluding) q lies in the band.
        have hpq' : p < q := by
          refine lt_of_le_of_ne hpq ?_
          intro he
          exact h (he ▸ reaches (m + 1))
        have advance (j : ℕ) (hj : p + j ≤ q) : a (p + j) = a p + j * (m + 1) := by
          induction j with
          | zero => simp
          | succ j ihj =>
            have hj' : p + j < q := by omega
            rw [← Nat.add_assoc, band_step
              ((reaches m).trans (mono (Nat.le_add_right p j))) (below hj'),
              ihj hj'.le, Nat.succ_mul, Nat.add_assoc]
        have hlinear := advance (q - p) (by omega)
        rw [Nat.add_sub_of_le hpq] at hlinear
        have hprev : p ≤ q - 1 := by omega
        have hprev' : q - 1 < q := by omega
        have hy := band_step ((reaches m).trans (mono hprev)) (below hprev')
        rw [Nat.sub_add_cancel (show 1 ≤ q by omega)] at hy
        have hylo : (m + 1) * d ≤ a q := reaches (m + 1)
        have hyhi : a q < (m + 1) * k := by
          have hb := below hprev'
          have hprod := prod (m + 1)
          omega
        let r := (m + 1) * k - a q - 1
        have hr : r < m + 1 := by
          have hprod := prod (m + 1)
          omega
        have hsplit : josephus k m + k - 1 = r + (q - p) * (m + 1) := by
          have hJ := (josephus_range k m hk hm).1
          have hprod : (m + 1) * k = m * k + k := Nat.succ_mul _ _
          omega
        rw [hsplit, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
        omega
  refine ⟨cross n, cross_pos n hn, pred_below n hn, reaches n, ?_⟩
  change josephus k n = n * k - a (cross n)
  rw [← invariant n hn, Nat.add_sub_cancel_left]

end MetaMathlibExt
