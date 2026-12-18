/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Periods forced by balance across rows

At time `t`, exactly `d t` of `m` rows must receive a unit. Balance compares two rows
on the same window, not two windows of the same length in a given row. Shifted integer
quotients of the cumulative demand give a solution for any stream with `d t ≤ m`.

For periodic demand, every balanced solution has the same set of common row periods.
The obstruction is divisibility of the total demand in one period by the row count.
-/

@[expose] public section

namespace MathlibExt.Combinatorics

open Finset

/-- A binary roster meeting the demand in every column and giving any two rows totals
within one of each other on every finite window, including those crossing a period boundary. -/
def BalancedRoster {m : ℕ} (d : ℕ → ℕ) (a : Fin m → ℕ → ℕ) : Prop :=
  (∀ i t, a i t ≤ 1) ∧ (∀ t, ∑ i, a i t = d t) ∧
    ∀ (s n : ℕ) (i j : Fin m),
      ∑ k ∈ range n, a i (s + k) ≤ (∑ k ∈ range n, a j (s + k)) + 1

variable {m p : ℕ} {d : ℕ → ℕ} {a : Fin m → ℕ → ℕ}

private theorem sum_offsets (hm : 0 < m) (t : ℕ) :
    ∑ i : Fin m, (t + i.val) / m = t := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (t + i) / m) m]
  induction t with
  | zero =>
    apply sum_eq_zero
    intro i hi
    rw [zero_add, Nat.div_eq_of_lt (mem_range.mp hi)]
  | succ t ih =>
    have h := (sum_range_succ' (fun i => (t + i) / m) m).symm.trans
      (sum_range_succ (fun i => (t + i) / m) m)
    simp only [add_zero, Nat.add_div_right t hm, ih] at h
    have e : ∑ i ∈ range m, (t.succ + i) / m = ∑ i ∈ range m, (t + (i + 1)) / m := by
      apply sum_congr rfl
      intro i _
      rw [show t.succ + i = t + (i + 1) by omega]
    rw [e]
    omega

/-- Every stream of demands at most `m` can be served by `m > 0` binary rows with
simultaneous balance on all finite windows. No periodicity is needed. -/
theorem exists_balanced_roster (hm : 0 < m) (hd : ∀ t, d t ≤ m) :
    ∃ a : Fin m → ℕ → ℕ, BalancedRoster d a := by
  let D (t : ℕ) := ∑ k ∈ range t, d k
  have step (t : ℕ) : D (t + 1) = D t + d t := sum_range_succ _ _
  let F (i : Fin m) (t : ℕ) := (D t + i.val) / m
  let b (i : Fin m) (t : ℕ) := F i (t + 1) - F i t
  have inc (i : Fin m) (t : ℕ) : F i t + b i t = F i (t + 1) := by
    have h : F i t ≤ F i (t + 1) := Nat.div_le_div_right (by rw [step]; omega)
    exact Nat.add_sub_of_le h
  have gap (i j : Fin m) (h : i ≤ j) (t : ℕ) :
      F i t ≤ F j t ∧ F j t ≤ F i t + 1 := by
    constructor
    · exact Nat.div_le_div_right (Nat.add_le_add_left (show i.val ≤ j.val from h) _)
    · unfold F
      rw [← Nat.add_div_right _ hm]
      exact Nat.div_le_div_right (by omega)
  have window (i : Fin m) (s n : ℕ) :
      F i s + ∑ k ∈ range n, b i (s + k) = F i (s + n) := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ← add_assoc, ih, inc, add_assoc]
  refine ⟨b, ?_, ?_, ?_⟩
  · intro i t
    have h : F i (t + 1) ≤ F i t + 1 := by
      unfold F
      rw [step, ← Nat.add_div_right _ hm]
      exact Nat.div_le_div_right (by have := hd t; omega)
    exact Nat.sub_le_iff_le_add.mpr (by omega)
  · intro t
    have h := sum_congr (s₁ := univ) rfl (fun i _ => inc i t)
    rw [sum_add_distrib] at h
    have total (n : ℕ) : ∑ i, F i n = D n := sum_offsets hm _
    rw [total, total, step] at h
    exact Nat.add_left_cancel h
  · intro s n i j
    have hi := window i s n
    have hj := window j s n
    rcases le_total i j with h | h
    · have h₁ := gap i j h s
      have h₂ := gap i j h (s + n)
      omega
    · have h₁ := gap j i h s
      have h₂ := gap j i h (s + n)
      omega

private theorem slide (f : ℕ → ℕ) (s n : ℕ) :
    (∑ k ∈ range n, f (s + k)) + f (s + n) =
      (∑ k ∈ range n, f (s + 1 + k)) + f s := by
  rw [← sum_range_succ (fun k => f (s + k)), sum_range_succ', add_zero]
  congr 1
  exact sum_congr rfl fun i _ => congrArg f (by omega)

private theorem period_sum (h : ∀ t, d (t + p) = d t) (s : ℕ) :
    ∑ k ∈ range p, d (s + k) = ∑ k ∈ range p, d k := by
  induction s with
  | zero => simp
  | succ s ih =>
    have e := slide d s p
    rw [h, ih] at e
    exact (Nat.add_right_cancel e).symm

private theorem equal_load {v : Fin m → ℕ} {u : ℕ} (hs : ∑ i, v i = m * u)
    (hb : ∀ i j, v i ≤ v j + 1) (i : Fin m) : v i = u := by
  have total : ∑ _i : Fin m, u = ∑ i, v i := by simp [hs]
  rcases lt_trichotomy (v i) u with h | h | h
  · have lt : ∑ j, v j < ∑ _j : Fin m, u :=
      sum_lt_sum (fun j _ => by have := hb j i; omega) ⟨i, mem_univ _, h⟩
    exact absurd total (ne_of_gt lt)
  · exact h
  · have lt : ∑ _j : Fin m, u < ∑ j, v j :=
      sum_lt_sum (fun j _ => by have := hb i j; omega) ⟨i, mem_univ _, h⟩
    exact absurd total (ne_of_lt lt)

/-- A shift is a common period of all rows of a balanced roster exactly when it is a
period of the demand and the total demand in the period is divisible by the row count.
This holds for *every* balanced roster, not just the shifted-quotient construction. -/
theorem balanced_roster_period_iff (hm : 0 < m) (ha : BalancedRoster d a) (p : ℕ) :
    (∀ i t, a i (t + p) = a i t) ↔ (∀ t, d (t + p) = d t) ∧ m ∣ ∑ k ∈ range p, d k := by
  obtain ⟨_, col, bal⟩ := ha
  have total (s : ℕ) : ∑ i, ∑ k ∈ range p, a i (s + k) = ∑ k ∈ range p, d (s + k) := by
    rw [sum_comm]
    exact sum_congr rfl fun k _ => col _
  constructor
  · intro h
    refine ⟨fun t => by rw [← col, ← col t]; exact sum_congr rfl fun i _ => h i t, ?_⟩
    let v (i : Fin m) := ∑ k ∈ range p, a i k
    have twice (i : Fin m) : ∑ k ∈ range (p + p), a i (0 + k) = v i + v i := by
      simp only [zero_add, sum_range_add, v]
      exact congrArg _ (sum_congr rfl fun k _ => by rw [add_comm p k, h])
    have le (i j : Fin m) : v i ≤ v j := by
      have e := bal 0 (p + p) i j
      rw [twice, twice] at e
      omega
    let z : Fin m := ⟨0, hm⟩
    have he (i : Fin m) : v i = v z := le_antisymm (le i z) (le z i)
    refine ⟨v z, ?_⟩
    have hs : ∑ i, v i = ∑ k ∈ range p, d k := by simpa only [zero_add] using total 0
    rw [← hs]
    simp [he]
  · rintro ⟨hd, u, hu⟩ i t
    have eq (s : ℕ) : ∑ k ∈ range p, a i (s + k) = u := by
      have hs := (total s).trans ((period_sum hd s).trans hu)
      exact equal_load hs (bal s p) i
    have e := slide (a i) t p
    rw [eq, eq] at e
    exact Nat.add_left_cancel e

/-- For periodic demand with period `p` and period total `T`, the numbers of repeats
of the demand block that return all rows to their original phases are precisely the
multiples of `m / gcd m T`. The given period need not be the least demand period. -/
theorem balanced_roster_repetition_iff (hm : 0 < m) (ha : BalancedRoster d a)
    (hd : ∀ t, d (t + p) = d t) (q : ℕ) :
    (∀ i t, a i (t + q * p) = a i t) ↔ m / m.gcd (∑ k ∈ range p, d k) ∣ q := by
  let T := ∑ k ∈ range p, d k
  have rep (r t : ℕ) : d (t + r * p) = d t := by
    induction r with
    | zero => simp
    | succ r ih => rw [Nat.succ_mul, ← add_assoc, hd, ih]
  have hs (r : ℕ) : ∑ k ∈ range (r * p), d k = r * T := by
    induction r with
    | zero => simp
    | succ r ih => rw [Nat.succ_mul, sum_range_add, ih, period_sum hd, Nat.succ_mul]
  rw [balanced_roster_period_iff hm ha, and_iff_right (rep q), hs]
  have hg := Nat.gcd_pos_of_pos_left T hm
  have fac : m.gcd T * (q * (T / m.gcd T)) = q * T := by
    rw [mul_left_comm, Nat.mul_div_cancel' (Nat.gcd_dvd_right m T)]
  have e := Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left m T) hg (c := q * (T / m.gcd T))
  rw [fac] at e
  exact e.symm.trans ⟨(Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_right,
    fun h => dvd_mul_of_dvd_left h _⟩

end MathlibExt.Combinatorics
