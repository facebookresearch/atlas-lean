/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:
`P2M/Sol/S_ModularCurve_CupPairing_exists_isParabolicHom_eq_sub_of_forall_finsum_eq_zero.lean`
(https://github.com/anthropics/fermats-last-theorem/tree/6e837e75355538c7f80bab5b956861e86c4eacc2).
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
The upstream NOTICE also credits Mathlib and its respective authors, under the same license.
Adapted portion: `ModularCurve.CupPairing.OrbitSum.sum_range_mul_of_periodic`.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Ring

/-!
# Counting multiples and periodic predicates in finite ranges

These lemmas compare counts below natural-number bounds. The first counts a predicate supported on
multiples of a positive integer; the second counts a periodic predicate over whole periods.
A periodic sequence in an additive commutative group sums over whole periods to the
number of periods times its sum over one period.

## References

The proofs of `Finset.card_filter_multiples` and `Finset.card_filter_periodic` were moved from
`MathlibExt.NumberTheory.DivisorsShortIntervalCardUnsolvableSqAddPrimePow`, which used them to count
residues for Lemma 4 of Patrick Letendre, *Divisors of an Integer in a Short Interval*,
INTEGERS 26 (2026), Article A115.
The periodic sum lemma was moved from `MathlibExt.NumberTheory.ModularForms.CupPairing.OrbitSum`.
-/

namespace Finset

/-- **Counting on multiples.** If every natural number satisfying `P` is a multiple of positive
`p`, its count below `p * n` equals the count of `P (p * x)` for `x < n`. -/
public theorem card_filter_multiples (p n : ℕ) (hp : 0 < p) (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ x, P x → p ∣ x) :
    ((Finset.range (p * n)).filter P).card =
      ((Finset.range n).filter fun x => P (p * x)).card := by
  symm
  apply Finset.card_bij (fun x _ => p * x)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
    exact ⟨Nat.mul_lt_mul_of_pos_left hx.1 hp, hx.2⟩
  · intro x _ y _ h
    exact Nat.eq_of_mul_eq_mul_left hp h
  · intro x hx
    obtain ⟨hxlt, hxP⟩ := Finset.mem_filter.mp hx
    obtain ⟨z, rfl⟩ := hP x hxP
    refine ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hxP⟩, rfl⟩
    exact (Nat.mul_lt_mul_left hp).mp (Finset.mem_range.mp hxlt)

/-- **Counting full periods.** If `P` depends only on the residue modulo positive `n`, its count
below `k * n` is `k` times its count below `n`. -/
public theorem card_filter_periodic (n k : ℕ) (hn : 0 < n) (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ x, P (x % n) ↔ P x) :
    ((Finset.range (k * n)).filter P).card = k * ((Finset.range n).filter P).card := by
  calc
    _ = ((Finset.range k).product ((Finset.range n).filter P)).card := by
      symm
      apply Finset.card_bij (fun a _ => a.1 * n + a.2)
      · intro a ha
        obtain ⟨ha, hb⟩ := Finset.mem_product.mp ha
        obtain ⟨hb, hPb⟩ := Finset.mem_filter.mp hb
        have hal := Finset.mem_range.mp ha
        have hbl := Finset.mem_range.mp hb
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
        · calc
            a.1 * n + a.2 < a.1 * n + n := Nat.add_lt_add_left hbl _
            _ = (a.1 + 1) * n := by ring
            _ ≤ k * n := Nat.mul_le_mul_right n hal
        · apply (hP _).mp
          simpa [Nat.add_mod, Nat.mod_eq_of_lt hbl] using hPb
      · intro a ha b hb he
        have ha2 := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp ha).2).1
        have hb2 := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp hb).2).1
        have hfirst := congrArg (fun x => x / n) he
        have hsecond := congrArg (fun x => x % n) he
        apply Prod.ext
        · simpa [Nat.add_div, Nat.div_eq_of_lt ha2, Nat.div_eq_of_lt hb2,
            Nat.mod_eq_of_lt ha2, Nat.mod_eq_of_lt hb2, hn, hn.ne',
            not_le.mpr ha2, not_le.mpr hb2] using hfirst
        · simpa [Nat.add_mod, Nat.mod_eq_of_lt ha2, Nat.mod_eq_of_lt hb2] using hsecond
      · intro x hx
        obtain ⟨hxl, hPx⟩ := Finset.mem_filter.mp hx
        have hxm : x % n < n := Nat.mod_lt _ hn
        refine ⟨(x / n, x % n), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
        · exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hn).mpr
            (by simpa [mul_comm] using Finset.mem_range.mp hxl))
        · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hxm, (hP x).mpr hPx⟩
        · simpa [mul_comm] using Nat.div_add_mod x n
    _ = _ := by simp

end Finset

namespace ModularCurve.CupPairing.OrbitSum

variable {M : Type*} [AddCommGroup M]

/-- **Sum over whole periods.** For a sequence in an additive commutative group with period `w`,
the sum of its first `w * m` terms is `m` copies of the sum of its first `w` terms. -/
public theorem sum_range_mul_of_periodic (F : ℕ → M) (w : ℕ) (hF : ∀ k, F (k + w) = F k) (m : ℕ) :
    ∑ k ∈ Finset.range (w * m), F k = m • ∑ k ∈ Finset.range w, F k := by
  have hper : ∀ m k, F (w * m + k) = F k := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro k
      rw [Nat.mul_succ, show w * m + w + k = w * m + (k + w) by ring, ih, hF]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, succ_nsmul]
    congr 1
    exact Finset.sum_congr rfl fun k _ => hper m k

end ModularCurve.CupPairing.OrbitSum
