/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.PeriodicTilingConjecture.Sudoku.Basic

/-!
# Counting lemmas for the structure of Sudoku solutions

Finite counting facts used in Section 9 of R. Greenfeld and T. Tao, *A counterexample to the
periodic tiling conjecture*, Ann. of Math. 200 (2024), once all upper densities are replaced by
averages over one period:

* an affine function `n ↦ a n + b` modulo `q = 2^s` that is not identically zero takes the value
  `q/2` at least as often on `{1, …, N}` as the value `0` (this replaces the order bookkeeping of
  Lemma 9.2);
* the function `j ↦ fq (a j + c)` with `a` odd takes each value at most twice on
  `{0, …, q - 1}` (the computation (9.6));
* a residue class modulo `q` meets `{0, …, P - 1}` in `P / q` points when `q ∣ P` (Lemma 9.1).
-/

@[expose] public section

namespace MathlibExt.Combinatorics.PeriodicTiling.Sudoku

open Finset

variable {s : ℕ}

/-- Sums over `{1, …, N}` as sums over `range N`. -/
theorem sum_Icc_one_eq_sum_range {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℕ → M) :
    ∑ n ∈ Icc 1 N, f n = ∑ n ∈ range N, f (n + 1) := by
  refine Finset.sum_nbij' (fun n => n - 1) (fun n => n + 1) ?_ ?_ ?_ ?_ ?_
  · intro n hn; simp only [mem_Icc] at hn; simp only [mem_range]; omega
  · intro n hn; simp only [mem_range] at hn; simp only [mem_Icc]; omega
  · intro n hn; simp only [mem_Icc] at hn; omega
  · intro n _; omega
  · intro n hn; simp only [mem_Icc] at hn; congr 1; omega

/-- Splitting `range (q * J)` into `J` blocks of length `q`. -/
theorem sum_range_mul_eq {M : Type*} [AddCommMonoid M] (q J : ℕ) (f : ℕ → M) :
    ∑ n ∈ range (q * J), f n = ∑ j ∈ range J, ∑ r ∈ range q, f (q * j + r) := by
  induction J with
  | zero => simp
  | succ J ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

/-- An affine function modulo `q = 2^s` that is not identically zero takes the value `q/2` at
least as often on `{1, …, N}` as the value `0`, when `q ∣ N`. -/
theorem card_filter_eq_zero_le_card_filter_eq_half (hs : 1 ≤ s) {N : ℕ} (hN : 0 < N)
    (hqN : 2 ^ s ∣ N) {a b : ℤ} (hab : (a : ZMod (2 ^ s)) ≠ 0 ∨ (b : ZMod (2 ^ s)) ≠ 0) :
    #{n ∈ (Icc 1 N : Finset ℕ) | ((a * ((n : ℕ) : ℤ) + b : ℤ) : ZMod (2 ^ s)) = 0} ≤
      #{n ∈ (Icc 1 N : Finset ℕ) | ((a * ((n : ℕ) : ℤ) + b : ℤ) : ZMod (2 ^ s)) = half s} := by
  rcases Finset.eq_empty_or_nonempty
      {n ∈ (Icc 1 N : Finset ℕ) | ((a * ((n : ℕ) : ℤ) + b : ℤ) : ZMod (2 ^ s)) = 0}
    with h | ⟨n₁, hn₁⟩
  · rw [h, card_empty]; exact Nat.zero_le _
  have ha : (a : ZMod (2 ^ s)) ≠ 0 := by
    intro ha
    simp only [mem_filter] at hn₁
    have := hn₁.2
    push_cast at this
    rw [ha, zero_mul, zero_add] at this
    exact hab.elim (· ha) (· this)
  obtain ⟨t, ht⟩ := exists_mul_eq_half hs ha
  refine card_le_card_of_injOn (fun n => (n - 1 + t) % N + 1) ?_ ?_
  · intro n hn
    simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq] at hn ⊢
    refine ⟨⟨by omega, by have := Nat.mod_lt (n - 1 + t) hN; omega⟩, ?_⟩
    have hcast : (((n - 1 + t) % N + 1 : ℕ) : ZMod (2 ^ s)) = (n : ZMod (2 ^ s)) + t := by
      have h1 : (((n - 1 + t) % N : ℕ) : ZMod (2 ^ s)) = ((n - 1 + t : ℕ) : ZMod (2 ^ s)) := by
        rw [ZMod.natCast_eq_natCast_iff', Nat.mod_mod_of_dvd _ hqN]
      push_cast [h1]
      rw [Nat.cast_sub hn.1.1]
      ring
    have h2 := hn.2
    push_cast at h2
    rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, hcast]
    linear_combination h2 + ht
  · intro n hn n' hn' h
    simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq] at hn hn'
    have h' : (n - 1 + t) % N = (n' - 1 + t) % N := by simpa using h
    have h'' : n - 1 ≡ n' - 1 [MOD N] := Nat.ModEq.add_right_cancel' t h'
    unfold Nat.ModEq at h''
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h''
    omega

/-- The function `j ↦ fq s (a j + c)` with `a` odd takes each value at most twice on
`{0, …, q - 1}`, `q = 2^s` (the computation (9.6)). -/
theorem card_filter_fq_eq_le_two {a : ℤ} (ha : Odd a) (c : ℤ) (v : ZMod (2 ^ s)) :
    #{j ∈ range (2 ^ s) | fq s (a * ((j : ℕ) : ℤ) + c) = v} ≤ 2 := by
  have hone : ∀ w : ZMod (2 ^ s),
      #{j ∈ range (2 ^ s) | ((a * ((j : ℕ) : ℤ) + c : ℤ) : ZMod (2 ^ s)) = w} ≤ 1 := by
    intro w
    refine Finset.card_le_one.mpr fun x hx y hy => ?_
    simp only [mem_filter, mem_range] at hx hy
    have h : (a : ZMod (2 ^ s)) * ((x : ZMod (2 ^ s)) - y) = 0 := by
      have h1 := hx.2; have h2 := hy.2
      push_cast at h1 h2
      linear_combination h1 - h2
    exact natCast_inj_of_lt hx.1 hy.1 (sub_eq_zero.mp (eq_zero_of_odd_mul_eq_zero ha h))
  calc #{j ∈ range (2 ^ s) | fq s (a * ((j : ℕ) : ℤ) + c) = v}
      ≤ #({j ∈ range (2 ^ s) | ((a * ((j : ℕ) : ℤ) + c : ℤ) : ZMod (2 ^ s)) = 0} ∪
          {j ∈ range (2 ^ s) | ((a * ((j : ℕ) : ℤ) + c : ℤ) : ZMod (2 ^ s)) = v}) := by
        refine card_le_card fun j hj => ?_
        simp only [mem_filter, mem_union] at hj ⊢
        by_cases h0 : ((a * ((j : ℕ) : ℤ) + c : ℤ) : ZMod (2 ^ s)) = 0
        · exact Or.inl ⟨hj.1, h0⟩
        · exact Or.inr ⟨hj.1, by rw [← fq_eq_cast_of_cast_ne_zero h0]; exact hj.2⟩
    _ ≤ 1 + 1 := (card_union_le _ _).trans (add_le_add (hone 0) (hone v))

/-- A residue class modulo `q = 2^s` meets `{0, …, P - 1}` in at most `P / q` points when
`q ∣ P`. -/
theorem card_filter_cast_eq_mul_le {P : ℕ} (hqP : 2 ^ s ∣ P) (r : ZMod (2 ^ s)) :
    #{m ∈ range P | (((m : ℕ) : ℤ) : ZMod (2 ^ s)) = r} * 2 ^ s ≤ P := by
  have h : #{m ∈ range P | (((m : ℕ) : ℤ) : ZMod (2 ^ s)) = r} ≤ P / 2 ^ s := by
    have := card_le_card_of_injOn (s := {m ∈ range P | (((m : ℕ) : ℤ) : ZMod (2 ^ s)) = r})
      (t := range (P / 2 ^ s)) (fun m => m / 2 ^ s) ?_ ?_
    · simpa using this
    · intro m hm
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq, coe_range, Set.mem_Iio] at hm ⊢
      exact Nat.div_lt_div_of_lt_of_dvd hqP hm.1
    · intro m hm m' hm' h
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hm hm'
      have hc : (m : ZMod (2 ^ s)) = m' := by
        have := hm.2.trans hm'.2.symm
        simpa using this
      rw [ZMod.natCast_eq_natCast_iff'] at hc
      have := Nat.div_add_mod m (2 ^ s)
      have := Nat.div_add_mod m' (2 ^ s)
      simp only at h
      rw [h, hc] at *
      omega
  calc _ ≤ P / 2 ^ s * 2 ^ s := Nat.mul_le_mul_right _ h
    _ = P := Nat.div_mul_cancel hqP

end MathlibExt.Combinatorics.PeriodicTiling.Sudoku
