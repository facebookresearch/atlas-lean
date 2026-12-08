/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Sequences.Unimodal
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Basic.Real.Basic
import Mathlib.Order.SuccPred.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A finite sequence and the chord through its endpoints

Let `π : ℕ → ℝ` with `π 0 = 0`, and compare `π i` with the chord `(i / N) π N` through `(0, 0)`
and `(N, π N)`, that is, compare `N π i` with `i π N`. The comparison is decided by the shape of
the increments `s k = π (k + 1) - π k`, for `k < N`:

* increments that do not decrease (`MonotoneOn s (Set.Iio N)`, a convex sequence) keep the
  sequence weakly below the chord, and strictly increasing ones keep it strictly below at the
  interior indices;
* increments that do not increase (`AntitoneOn s (Set.Iio N)`, a concave sequence) keep it weakly
  above, strictly decreasing ones strictly above;
* increments that first increase and then decrease, a hill
  (`MathlibExt.Combinatorics.Sequences.Unimodal.IsUnimodal s (N - 1)`), make the sequence cross
  the chord at most once, upwards: if `j π N ≤ N π j` at some index `1 ≤ j`, then
  `k π N ≤ N π k` at every `j ≤ k < N`, and the same with both inequalities strict. Increments
  that first decrease and then increase, a valley (`IsUnimodal (fun k => -s k) (N - 1)`), give
  the mirror statements, the sequence crossing the chord at most once downwards.

`monotoneOn_of_le_succ`, `antitoneOn_of_succ_le`, `strictMonoOn_of_lt_succ` and
`strictAntiOn_of_succ_lt` build the monotonicity hypotheses from the one-step comparisons.

## Main results

* `MathlibExt.Order.SequenceChord.mul_le_mul_of_increments_monotoneOn`,
  `mul_lt_mul_of_increments_strictMonoOn`: a convex sequence lies below the chord.
* `mul_le_mul_of_increments_antitoneOn`, `mul_lt_mul_of_increments_strictAntiOn`: a concave
  sequence lies above the chord.
* `mul_le_mul_of_increments_valley`, `mul_lt_mul_of_increments_valley`: a sequence whose
  increments form a valley crosses the chord at most once, downwards.
* `mul_le_mul_of_increments_hill`, `mul_lt_mul_of_increments_hill`: a sequence whose increments
  form a hill crosses the chord at most once, upwards.
-/

@[expose] public section

open Finset

namespace MathlibExt.Order.SequenceChord

open MathlibExt.Combinatorics.Sequences.Unimodal

variable {N m : ℕ} {π : ℕ → ℝ}

-- The partial sums of the increments of `π`, for `π 0 = 0`: `π i = ∑_{k < i} (π (k+1) - π k)`.
private theorem sum_increments (h0 : π 0 = 0) (i : ℕ) :
    ∑ k ∈ range i, (π (k + 1) - π k) = π i := by
  rw [Finset.sum_range_sub π i, h0, sub_zero]

/-- **A convex sequence lies below the chord through its endpoints.** Let `π : ℕ → ℝ` with
`π 0 = 0` whose increments `s k = π (k + 1) - π k` do not decrease below `N`:
`MonotoneOn s (Set.Iio N)`. Then `N π i ≤ i π N` for every `i ≤ N`, that is, the sequence stays
weakly below the chord through `(0, 0)` and `(N, π N)`.

Source: derived here, from `∑_{k < i} s k ≤ i s_{i-1}` and `∑_{i ≤ k < N} s k ≥ (N - i) s_{i-1}`.
-/
theorem mul_le_mul_of_increments_monotoneOn (h0 : π 0 = 0)
    (hmono : MonotoneOn (fun k => π (k + 1) - π k) (Set.Iio N)) {i : ℕ} (hi : i ≤ N) :
    (N : ℝ) * π i ≤ i * π N := by
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · simp [h0]
  obtain ⟨p, rfl⟩ : ∃ p, i = p + 1 := ⟨i - 1, by omega⟩
  set s : ℕ → ℝ := fun k => π (k + 1) - π k with hs
  have hcard : ((N - (p + 1) : ℕ) : ℝ) = (N : ℝ) - (p + 1) := by
    rw [Nat.cast_sub hi]
    push_cast
    ring
  have hsplit : ∑ k ∈ range (p + 1), s k + ∑ k ∈ Ico (p + 1) N, s k = ∑ k ∈ range N, s k :=
    Finset.sum_range_add_sum_Ico _ hi
  have hlow : ∑ k ∈ range (p + 1), s k ≤ (p + 1 : ℝ) * s p := by
    calc ∑ k ∈ range (p + 1), s k ≤ ∑ _k ∈ range (p + 1), s p :=
          Finset.sum_le_sum fun k hk => hmono (Set.mem_Iio.2 (by simp at hk; omega))
            (Set.mem_Iio.2 (by omega)) (by simp at hk; omega)
      _ = (p + 1 : ℝ) * s p := by simp [mul_comm]
  have hhigh : ((N : ℝ) - (p + 1)) * s p ≤ ∑ k ∈ Ico (p + 1) N, s k := by
    calc ((N : ℝ) - (p + 1)) * s p = ∑ _k ∈ Ico (p + 1) N, s p := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, hcard]
      _ ≤ ∑ k ∈ Ico (p + 1) N, s k :=
          Finset.sum_le_sum fun k hk => hmono (Set.mem_Iio.2 (by omega))
            (Set.mem_Iio.2 (by simp at hk; omega)) (by simp at hk; omega)
  have hpi : π (p + 1) = ∑ k ∈ range (p + 1), s k := (sum_increments h0 (p + 1)).symm
  have hpiN : π N = ∑ k ∈ range N, s k := (sum_increments h0 N).symm
  have hiN : ((p : ℝ) + 1) ≤ N := by exact_mod_cast hi
  rw [hpi, hpiN, ← hsplit]
  push_cast
  nlinarith [hlow, hhigh, sub_nonneg.2 hiN]

/-- **A strictly convex sequence lies strictly below the chord through its endpoints.** Let
`π : ℕ → ℝ` with `π 0 = 0` whose increments `s k = π (k + 1) - π k` strictly increase below `N`:
`StrictMonoOn s (Set.Iio N)`. Then `N π i < i π N` for every `1 ≤ i < N`.

Source: derived here, as for `mul_le_mul_of_increments_monotoneOn`, with one strict step. -/
theorem mul_lt_mul_of_increments_strictMonoOn (h0 : π 0 = 0)
    (hmono : StrictMonoOn (fun k => π (k + 1) - π k) (Set.Iio N)) {i : ℕ} (hi0 : 1 ≤ i)
    (hiN : i < N) : (N : ℝ) * π i < i * π N := by
  obtain ⟨p, rfl⟩ : ∃ p, i = p + 1 := ⟨i - 1, by omega⟩
  set s : ℕ → ℝ := fun k => π (k + 1) - π k with hs
  have hcard : ((N - (p + 1) : ℕ) : ℝ) = (N : ℝ) - (p + 1) := by
    rw [Nat.cast_sub hiN.le]
    push_cast
    ring
  have hsplit : ∑ k ∈ range (p + 1), s k + ∑ k ∈ Ico (p + 1) N, s k = ∑ k ∈ range N, s k :=
    Finset.sum_range_add_sum_Ico _ hiN.le
  have hlow : ∑ k ∈ range (p + 1), s k ≤ (p + 1 : ℝ) * s p := by
    calc ∑ k ∈ range (p + 1), s k ≤ ∑ _k ∈ range (p + 1), s p := by
          refine Finset.sum_le_sum fun k hk => ?_
          rcases Nat.lt_or_ge k p with h | h
          · exact (hmono (Set.mem_Iio.2 (by omega)) (Set.mem_Iio.2 (by omega)) h).le
          · obtain rfl : k = p := by simp at hk; omega
            exact le_rfl
      _ = (p + 1 : ℝ) * s p := by simp [mul_comm]
  have hhigh : ((N : ℝ) - (p + 1)) * s p < ∑ k ∈ Ico (p + 1) N, s k := by
    have hne : (Ico (p + 1) N).Nonempty := ⟨p + 1, by simp; omega⟩
    calc ((N : ℝ) - (p + 1)) * s p = ∑ _k ∈ Ico (p + 1) N, s p := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, hcard]
      _ < ∑ k ∈ Ico (p + 1) N, s k :=
          Finset.sum_lt_sum_of_nonempty hne fun k hk =>
            hmono (Set.mem_Iio.2 (by omega)) (Set.mem_Iio.2 (by simp at hk; omega))
              (by simp at hk; omega)
  have hpi : π (p + 1) = ∑ k ∈ range (p + 1), s k := (sum_increments h0 (p + 1)).symm
  have hpiN : π N = ∑ k ∈ range N, s k := (sum_increments h0 N).symm
  have hiN' : ((p : ℝ) + 1) < N := by exact_mod_cast hiN
  rw [hpi, hpiN, ← hsplit]
  push_cast
  nlinarith [hlow, hhigh, sub_pos.2 hiN']

/-- **A concave sequence lies above the chord through its endpoints.** Let `π : ℕ → ℝ` with
`π 0 = 0` whose increments `s k = π (k + 1) - π k` do not increase below `N`:
`AntitoneOn s (Set.Iio N)`. Then `i π N ≤ N π i` for every `i ≤ N`.

Source: derived here, from `mul_le_mul_of_increments_monotoneOn` applied to `-π`. -/
theorem mul_le_mul_of_increments_antitoneOn (h0 : π 0 = 0)
    (hanti : AntitoneOn (fun k => π (k + 1) - π k) (Set.Iio N)) {i : ℕ} (hi : i ≤ N) :
    (i : ℝ) * π N ≤ N * π i := by
  have h := mul_le_mul_of_increments_monotoneOn (π := fun n => -π n) (N := N) (by simp [h0])
    (fun p hp q hq hpq => by linarith [hanti hp hq hpq]) hi
  simp only [mul_neg] at h
  linarith

/-- **A strictly concave sequence lies strictly above the chord through its endpoints.** Let
`π : ℕ → ℝ` with `π 0 = 0` whose increments `s k = π (k + 1) - π k` strictly decrease below `N`:
`StrictAntiOn s (Set.Iio N)`. Then `i π N < N π i` for every `1 ≤ i < N`.

Source: derived here, from `mul_lt_mul_of_increments_strictMonoOn` applied to `-π`. -/
theorem mul_lt_mul_of_increments_strictAntiOn (h0 : π 0 = 0)
    (hanti : StrictAntiOn (fun k => π (k + 1) - π k) (Set.Iio N)) {i : ℕ} (hi0 : 1 ≤ i)
    (hiN : i < N) : (i : ℝ) * π N < N * π i := by
  have h := mul_lt_mul_of_increments_strictMonoOn (π := fun n => -π n) (N := N) (by simp [h0])
    (fun p hp q hq hpq => by linarith [hanti hp hq hpq]) hi0 hiN
  simp only [mul_neg] at h
  linarith

-- The chord defect `e i = N π i - i π N` as a sum of the defects `N s k - π N` of the increments.
private theorem defect_sum (h0 : π 0 = 0) (i : ℕ) :
    ∑ k ∈ range i, ((N : ℝ) * (π (k + 1) - π k) - π N) = (N : ℝ) * π i - i * π N := by
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_increments h0 i, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]

-- The core of the single-crossing results: with increments that do not increase up to `m` and do
-- not decrease from `m` on, the chord defect cannot be nonpositive at an index `j ≥ 1` and both
-- nonnegative and larger at a later index `k < N`.
private theorem not_defect_lt {j k : ℕ} (h0 : π 0 = 0)
    (hdec : ∀ p q, p ≤ q → q ≤ m → π (q + 1) - π q ≤ π (p + 1) - π p)
    (hinc : ∀ p q, m ≤ p → p ≤ q → q < N → π (p + 1) - π p ≤ π (q + 1) - π q)
    (hj : 1 ≤ j) (hjk : j ≤ k) (hk : k < N)
    (hej : (N : ℝ) * π j - j * π N ≤ 0) (hek : 0 ≤ (N : ℝ) * π k - k * π N)
    (hlt : (N : ℝ) * π j - j * π N < (N : ℝ) * π k - k * π N) : False := by
  set t : ℕ → ℝ := fun l => (N : ℝ) * (π (l + 1) - π l) - π N with ht
  have hsum : ∀ i, ∑ l ∈ range i, t l = (N : ℝ) * π i - i * π N := defect_sum h0
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hIco : ∑ l ∈ Ico j k, t l = ((N : ℝ) * π k - k * π N) - ((N : ℝ) * π j - j * π N) := by
    rw [← hsum j, ← hsum k, ← Finset.sum_range_add_sum_Ico t hjk]
    ring
  have hpos : (0 : ℝ) < ∑ l ∈ Ico j k, t l := by rw [hIco]; linarith
  obtain ⟨l, hl, htl⟩ : ∃ l ∈ Ico j k, 0 < t l := by
    by_contra hcon
    push Not at hcon
    exact absurd hpos (not_lt.2 (Finset.sum_nonpos fun l hl => hcon l hl))
  simp only [Finset.mem_Ico] at hl
  rcases Nat.lt_or_ge m l with hml | hlm
  · -- `l` lies in the increasing part, so every later increment has at least its defect
    have hge : ∀ p ∈ Ico k N, 0 < t p := by
      intro p hp
      simp only [Finset.mem_Ico] at hp
      have hpq := hinc l p (by omega) (by omega) hp.2
      have := mul_le_mul_of_nonneg_left hpq hN
      simp only [ht]
      simp only [ht] at htl
      linarith
    have hne : (Ico k N).Nonempty := ⟨k, by simp; omega⟩
    have hsumpos := Finset.sum_pos hge hne
    have hsplit : ∑ p ∈ Ico k N, t p =
        ((N : ℝ) * π N - N * π N) - ((N : ℝ) * π k - k * π N) := by
      rw [← hsum k, ← hsum N, ← Finset.sum_range_add_sum_Ico t hk.le]
      ring
    rw [hsplit] at hsumpos
    linarith
  · -- `l` lies in the decreasing part, so every earlier increment has at least its defect
    have hge : ∀ p ∈ range j, 0 < t p := by
      intro p hp
      simp only [Finset.mem_range] at hp
      have hpq := hdec p l (by omega) hlm
      have := mul_le_mul_of_nonneg_left hpq hN
      simp only [ht]
      simp only [ht] at htl
      linarith
    have hj0 : (range j).Nonempty := ⟨0, by simp; omega⟩
    have := Finset.sum_pos hge hj0
    rw [hsum j] at this
    linarith

-- A valley of increments, as `IsUnimodal` of their negatives records it, compares pairwise: they
-- do not increase up to the pivot and do not decrease from it on.
private theorem valley_pairwise (hv : IsUnimodal (fun k => -(π (k + 1) - π k)) (N - 1)) :
    ∃ m, (∀ p q, p ≤ q → q ≤ m → π (q + 1) - π q ≤ π (p + 1) - π p) ∧
      ∀ p q, m ≤ p → p ≤ q → q < N → π (p + 1) - π p ≤ π (q + 1) - π q := by
  obtain ⟨j, hjN, hup, hdown⟩ := hv
  refine ⟨j, fun p q hpq hq => ?_, fun p q hjp hpq hq => ?_⟩
  · have := antitoneOn_of_succ_le (f := fun k => π (k + 1) - π k) (s := Set.Iic j)
      Set.ordConnected_Iic (fun x _ _ hx => by
        simp only [Order.succ_eq_add_one] at hx ⊢
        have := hup x (by simpa using Nat.lt_of_succ_le (by simpa using hx))
        linarith)
    exact this (Set.mem_Iic.2 (hpq.trans hq)) (Set.mem_Iic.2 hq) hpq
  · have := monotoneOn_of_le_succ (f := fun k => π (k + 1) - π k) (s := Set.Ico j N)
      Set.ordConnected_Ico (fun x _ hx hsx => by
        simp only [Order.succ_eq_add_one] at hsx ⊢
        have := hdown x (Set.mem_Ico.1 hx).1 (by have := (Set.mem_Ico.1 hsx).2; omega)
        linarith)
    exact this (Set.mem_Ico.2 ⟨hjp, by omega⟩) (Set.mem_Ico.2 ⟨hjp.trans hpq, hq⟩) hpq

/-- **A sequence whose increments form a valley crosses the chord at most once, downwards.** Let
`π : ℕ → ℝ` with `π 0 = 0` whose increments `s k = π (k + 1) - π k` first do not increase and
then do not decrease: `IsUnimodal (fun k => -s k) (N - 1)`. If `N π j ≤ j π N` at an index
`1 ≤ j`, then `N π k ≤ k π N` at every index `j ≤ k < N`: once the sequence is at or below the
chord through `(0, 0)` and `(N, π N)`, it stays there up to the index `N - 1`.

Source: derived here. -/
theorem mul_le_mul_of_increments_valley {j k : ℕ} (h0 : π 0 = 0)
    (hv : IsUnimodal (fun k => -(π (k + 1) - π k)) (N - 1))
    (hj : 1 ≤ j) (hjk : j ≤ k) (hk : k < N) (h : (N : ℝ) * π j ≤ j * π N) :
    (N : ℝ) * π k ≤ k * π N := by
  obtain ⟨m, hdec, hinc⟩ := valley_pairwise hv
  by_contra hcon
  push Not at hcon
  exact not_defect_lt h0 hdec hinc hj hjk hk (by linarith) (by linarith) (by linarith)

/-- **A sequence whose increments form a valley stays strictly below the chord once it is.** Let
`π : ℕ → ℝ` with `π 0 = 0` whose increments `s k = π (k + 1) - π k` first do not increase and
then do not decrease: `IsUnimodal (fun k => -s k) (N - 1)`. If `N π j < j π N` at an index
`1 ≤ j`, then `N π k < k π N` at every index `j ≤ k < N`.

Source: derived here. -/
theorem mul_lt_mul_of_increments_valley {j k : ℕ} (h0 : π 0 = 0)
    (hv : IsUnimodal (fun k => -(π (k + 1) - π k)) (N - 1))
    (hj : 1 ≤ j) (hjk : j ≤ k) (hk : k < N) (h : (N : ℝ) * π j < j * π N) :
    (N : ℝ) * π k < k * π N := by
  obtain ⟨m, hdec, hinc⟩ := valley_pairwise hv
  by_contra hcon
  push Not at hcon
  exact not_defect_lt h0 hdec hinc hj hjk hk (by linarith) (by linarith) (by linarith)

/-- **A sequence whose increments form a hill crosses the chord at most once, upwards.** Let
`π : ℕ → ℝ` with `π 0 = 0` whose increments `s k = π (k + 1) - π k` first do not decrease and
then do not increase: `IsUnimodal s (N - 1)`. If `j π N ≤ N π j` at an index `1 ≤ j`, then
`k π N ≤ N π k` at every index `j ≤ k < N`.

Source: derived here, from `mul_le_mul_of_increments_valley` applied to `-π`. -/
theorem mul_le_mul_of_increments_hill {j k : ℕ} (h0 : π 0 = 0)
    (hu : IsUnimodal (fun k => π (k + 1) - π k) (N - 1))
    (hj : 1 ≤ j) (hjk : j ≤ k) (hk : k < N) (h : (j : ℝ) * π N ≤ N * π j) :
    (k : ℝ) * π N ≤ N * π k := by
  obtain ⟨p, hpN, hup, hdown⟩ := hu
  have hv : IsUnimodal (fun k => -((fun n => -π n) (k + 1) - (fun n => -π n) k)) (N - 1) := by
    refine ⟨p, hpN, fun i hi => ?_, fun i hpi hi => ?_⟩
    · have := hup i hi
      simp only
      linarith
    · have := hdown i hpi hi
      simp only
      linarith
  have h' := mul_le_mul_of_increments_valley (π := fun n => -π n) (N := N) (by simp [h0]) hv
    hj hjk hk (by simp only [mul_neg]; linarith)
  simp only [mul_neg] at h'
  linarith

/-- **A sequence whose increments form a hill stays strictly above the chord once it is.** Let
`π : ℕ → ℝ` with `π 0 = 0` whose increments `s k = π (k + 1) - π k` first do not decrease and
then do not increase: `IsUnimodal s (N - 1)`. If `j π N < N π j` at an index `1 ≤ j`, then
`k π N < N π k` at every index `j ≤ k < N`.

Source: derived here, from `mul_lt_mul_of_increments_valley` applied to `-π`. -/
theorem mul_lt_mul_of_increments_hill {j k : ℕ} (h0 : π 0 = 0)
    (hu : IsUnimodal (fun k => π (k + 1) - π k) (N - 1))
    (hj : 1 ≤ j) (hjk : j ≤ k) (hk : k < N) (h : (j : ℝ) * π N < N * π j) :
    (k : ℝ) * π N < N * π k := by
  obtain ⟨p, hpN, hup, hdown⟩ := hu
  have hv : IsUnimodal (fun k => -((fun n => -π n) (k + 1) - (fun n => -π n) k)) (N - 1) := by
    refine ⟨p, hpN, fun i hi => ?_, fun i hpi hi => ?_⟩
    · have := hup i hi
      simp only
      linarith
    · have := hdown i hpi hi
      simp only
      linarith
  have h' := mul_lt_mul_of_increments_valley (π := fun n => -π n) (N := N) (by simp [h0]) hv
    hj hjk hk (by simp only [mul_neg]; linarith)
  simp only [mul_neg] at h'
  linarith

end MathlibExt.Order.SequenceChord
