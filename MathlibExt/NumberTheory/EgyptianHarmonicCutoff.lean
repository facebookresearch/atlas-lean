/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import MathlibExt.NumberTheory.ShortEgyptianFractionsGreedy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Egyptian expansions beyond a prescribed denominator

Take the last harmonic prefix starting after the cutoff that still fits. Its remainder is
smaller than the next term. In any positive unit-fraction expansion of the remainder each
individual term is at most that remainder, so none collides with the prefix.

## References

* D. Eppstein, *Algorithms for Egyptian Fractions*, Methods Based on Approximation,
  [The Harmonic Method](https://ics.uci.edu/~eppstein/numth/egypt/approx.html).
-/

namespace MathlibExt.NumberTheory

open Finset

private lemma prefix_eq (D k : ℕ) :
    (∑ i ∈ Ioc D (D + k), (1 : ℚ) / i) = harmonic (D + k) - harmonic D := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show D + (k + 1) = D + k + 1 by omega, sum_Ioc_succ_top (by omega), ih, harmonic_succ]
    ring

/-- **Egyptian expansion above an arbitrary cutoff.** For every positive rational $q$ and every
natural number $D$ there is a finite set of positive denominators, all strictly greater than
$D$, whose reciprocals sum to $q$. This includes positive integers and improper fractions.

Source: D. Eppstein, *Algorithms for Egyptian Fractions*, Methods Based on Approximation,
The Harmonic Method, construction and correctness argument,
<https://ics.uci.edu/~eppstein/numth/egypt/approx.html>. -/
public theorem exists_egyptian_above (q : ℚ) (hq : 0 < q) (D : ℕ) :
    ∃ S : Finset ℕ, (∀ n ∈ S, D < n) ∧ (∑ n ∈ S, (1 : ℚ) / n) = q := by
  classical
  have hex : ∃ k : ℕ, q + harmonic D < harmonic (D + k) := by
    obtain ⟨K, hK⟩ := exists_nat_gt (Real.exp ((q : ℝ) + harmonic D))
    have h : (q : ℝ) + harmonic D < Real.log ((D + K : ℕ) + 1 : ℝ) := by
      apply (Real.lt_log_iff_exp_lt (by positivity)).mpr
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) D]
    refine ⟨K, ?_⟩
    have H := log_add_one_le_harmonic (D + K)
    push_cast at H h
    exact_mod_cast h.trans_le H
  let k := Nat.find hex - 1
  have hk : Nat.find hex = k + 1 := by
    have hne : Nat.find hex ≠ 0 := by
      intro he
      have H := Nat.find_spec hex
      rw [he] at H; simp at H; linarith
    dsimp [k]; omega
  have hprev : harmonic (D + k) ≤ q + harmonic D := le_of_not_gt (Nat.find_min hex (by omega))
  have hnext := Nat.find_spec hex
  rw [hk, show D + (k + 1) = D + k + 1 by omega, harmonic_succ] at hnext
  let r := q + harmonic D - harmonic (D + k)
  let S := Ioc D (D + k)
  have hS : ∑ i ∈ S, (1 : ℚ) / i = q - r := by dsimp [S,r]; rw [prefix_eq]; ring
  have hr : 0 ≤ r := sub_nonneg.mpr hprev
  have hsmall : r < 1 / (D + k + 1 : ℚ) := by dsimp [r]; push_cast at hnext; rw [one_div]; linarith
  by_cases hz : r = 0
  · exact ⟨S, fun _ h ↦ (mem_Ioc.mp h).1, by simpa [hz] using hS⟩
  have hrp := hr.lt_of_ne' hz
  have hr1 : r < 1 := hsmall.trans_le (one_div_le_one_div_of_le (by norm_num : (0:ℚ) < 1)
    (show 1 ≤ (D:ℚ) + k + 1 by
      linarith [Nat.cast_nonneg (α := ℚ) D, Nat.cast_nonneg (α := ℚ) k]) |>.trans_eq (by norm_num))
  have hrat : (r.num.natAbs : ℚ) / r.den = r := by
    have h : (r.num.natAbs : ℤ) = r.num := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hr)
    rw [← Int.cast_natCast, h, Rat.num_div_den]
  obtain ⟨l, hl, hden, hsum⟩ := EgyptianFraction.exists_expansion_of_proper_rational
    r.num.natAbs r.den (Int.natAbs_pos.mpr (by have := Rat.num_pos.mpr hrp; omega)) (by
      have hh := hrat.trans_lt hr1
      rw [div_lt_one (by exact_mod_cast r.den_pos)] at hh; exact_mod_cast hh)
  have htotal : (∑ i ∈ l.toFinset, (1:ℚ)/i) = r :=
    by
      rw [List.sum_toFinset _ (hl.imp LT.lt.ne)]
      have hmap (ns : List ℕ) : (ns.map (fun i : ℕ ↦ (1:ℚ)/i)).sum =
          ((ns.flatMap (fun i : ℕ ↦ [(i : ℚ)])).map (fun z ↦ 1 / z)).sum := by
        induction ns with
        | nil => rfl
        | cons n ns ih => simpa using ih
      exact (hmap l).trans (hsum.trans hrat)
  have hafter (i : ℕ) (hi : i ∈ l.toFinset) : D + k + 1 < i := by
    have he := (single_le_sum (f := fun n : ℕ ↦ (1:ℚ)/n) (fun j _ ↦ by positivity) hi).trans_eq
      htotal
    have hne := hden i (List.mem_toFinset.mp hi)
    have h := lt_of_one_div_lt_one_div (show (0 : ℚ) < i by exact_mod_cast (show 0 < i by omega))
      (he.trans_lt hsmall)
    exact_mod_cast h
  have dis : Disjoint S l.toFinset := disjoint_left.mpr fun i h hi ↦ by
    have := (mem_Ioc.mp h).2; have := hafter i hi; omega
  refine ⟨S ∪ l.toFinset, fun i hi ↦ (mem_union.mp hi).elim (fun h ↦ (mem_Ioc.mp h).1)
    (fun h ↦ by have := hafter i h; omega), ?_⟩
  rw [sum_union dis, hS, htotal]; ring

end MathlibExt.NumberTheory
