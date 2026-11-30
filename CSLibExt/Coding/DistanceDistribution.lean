/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Coding.LinearCode
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Distance distribution of a binary code

The distance distribution counts ordered pairs of codewords at each Hamming distance, normalized
by the size of the code. It applies to arbitrary finite binary codes, not only linear codes. For a
linear code, subtraction identifies each fiber over a word with the words of the specified weight.

## References

* P. Delsarte, *An algebraic approach to the association schemes of coding theory*,
  Philips Research Reports Supplements 10 (1973), inner distribution of a subset.
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*,
  North-Holland (1977), distance distributions and weight distributions.
-/

@[expose] public section

namespace Cslib.CodingTheory

open scoped BigOperators

variable {n : ℕ}

/-- The rational number of ordered pairs at distance `i`, divided by the code size. The usual
normalization laws are for nonempty codes. -/
def distanceDistribution (C : Finset (Fin n → ZMod 2)) (i : ℕ) : ℚ :=
  (((C ×ˢ C).filter fun p => hammingDist p.1 p.2 = i).card : ℚ) / C.card

/-- The normalized count is nonnegative, whether or not the code is nonempty. -/
theorem distanceDistribution_nonneg (C : Finset (Fin n → ZMod 2)) (i : ℕ) :
    0 ≤ distanceDistribution C i :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private theorem card_dist_zero (C : Finset (Fin n → ZMod 2)) :
    ((C ×ˢ C).filter fun p => hammingDist p.1 p.2 = 0).card = C.card := by
  refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
  · intro p hp
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  · intro p hp q hq h
    have ep := hammingDist_eq_zero.mp (Finset.mem_filter.mp hp).2
    have eq := hammingDist_eq_zero.mp (Finset.mem_filter.mp hq).2
    exact Prod.ext h (ep.symm.trans (h.trans eq))
  · intro x hx
    exact ⟨(x, x), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hx⟩, by simp⟩, rfl⟩

/-- In a nonempty code the distance-zero coefficient is one: only the diagonal contributes. -/
theorem distanceDistribution_zero (C : Finset (Fin n → ZMod 2)) (hC : C.Nonempty) :
    distanceDistribution C 0 = 1 := by
  have hn : (C.card : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hC.card_pos
  rw [distanceDistribution, card_dist_zero, div_self hn]

/-- The normalized counts over all Hamming distances sum to the number of codewords. -/
theorem sum_distanceDistribution (C : Finset (Fin n → ZMod 2)) (hC : C.Nonempty) :
    ∑ i ∈ Finset.range (n + 1), distanceDistribution C i = (C.card : ℚ) := by
  have hn : (C.card : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hC.card_pos
  have h : (C ×ˢ C).card = ∑ i ∈ Finset.range (n + 1),
      ((C ×ˢ C).filter fun p => hammingDist p.1 p.2 = i).card :=
    Finset.card_eq_sum_card_fiberwise (fun p _ => Finset.mem_range.mpr <|
      Nat.lt_succ_of_le (by simpa using (hammingDist_le_card_fintype (x := p.1) (y := p.2))))
  simp only [distanceDistribution, div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum, ← h,
    Finset.card_product, Nat.cast_mul]
  rw [mul_assoc, ← div_eq_mul_inv, div_self hn, mul_one]

private theorem distanceDistribution_eq_zero_iff (C : Finset (Fin n → ZMod 2))
    (hC : C.Nonempty) (i : ℕ) : distanceDistribution C i = 0 ↔
      ∀ p ∈ C ×ˢ C, hammingDist p.1 p.2 ≠ i := by
  have hn : (C.card : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hC.card_pos
  rw [distanceDistribution, div_eq_zero_iff, or_iff_left hn, Nat.cast_eq_zero,
    Finset.card_filter_eq_zero_iff]

/-- A nonempty code has minimum distance at least `d` precisely when the coefficients at
positive distances less than `d` vanish. The pairwise bound is vacuous for a singleton code. -/
theorem distanceDistribution_vanish_iff (C : Finset (Fin n → ZMod 2)) (hC : C.Nonempty) (d : ℕ) :
    (∀ i, 0 < i → i < d → distanceDistribution C i = 0) ↔
      ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y := by
  constructor
  · intro h x hx y hy hne
    by_contra! hlt
    have hp : 0 < hammingDist x y := Nat.pos_of_ne_zero (fun h0 => hne (hammingDist_eq_zero.mp h0))
    exact (distanceDistribution_eq_zero_iff C hC _).mp (h _ hp hlt) (x, y)
      (Finset.mem_product.mpr ⟨hx, hy⟩) rfl
  · intro h i hi hid
    refine (distanceDistribution_eq_zero_iff C hC i).mpr ?_
    intro p hp hd
    have hp' := Finset.mem_product.mp hp
    have hne : p.1 ≠ p.2 := fun he => hi.ne' (hd.symm.trans (hammingDist_eq_zero.mpr he))
    exact (not_le_of_gt hid) (hd ▸ h p.1 hp'.1 p.2 hp'.2 hne)

/-- If `S` enumerates the codewords of a binary linear code, its distance coefficient at `i`
is the number of words of weight `i`. The bijection sends `(x, y)` to `(y, x - y)`. -/
theorem distanceDistribution_eq_weightCount (C : LinearCode (ZMod 2) (Fin n))
    (S : Finset (Fin n → ZMod 2)) (hS : ∀ x, x ∈ S ↔ x ∈ C) (i : ℕ) :
    distanceDistribution S i = ((S.filter fun x => hammingNorm x = i).card : ℚ) := by
  have hpos : S.Nonempty := ⟨0, (hS 0).mpr C.zero_mem⟩
  have hn : (S.card : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hpos.card_pos
  have hcount : ((S ×ˢ S).filter fun p => hammingDist p.1 p.2 = i).card =
      (S ×ˢ (S.filter fun x => hammingNorm x = i)).card := by
    refine Finset.card_bij' (fun p _ => (p.2, p.1 - p.2))
      (fun q _ => (q.2 + q.1, q.1)) ?_ ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hm, hd⟩
      rcases Finset.mem_product.mp hm with ⟨hx, hy⟩
      exact Finset.mem_product.mpr ⟨hy, Finset.mem_filter.mpr
        ⟨(hS _).mpr (C.sub_mem ((hS _).mp hx) ((hS _).mp hy)),
          (hammingDist_eq_hammingNorm_sub _ _).symm.trans hd⟩⟩
    · intro q hq
      rcases Finset.mem_product.mp hq with ⟨hy, hz⟩
      rcases Finset.mem_filter.mp hz with ⟨hz, hw⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨(hS _).mpr (C.add_mem ((hS _).mp hz) ((hS _).mp hy)), hy⟩, ?_⟩
      simpa only [hammingDist_eq_hammingNorm_sub, add_sub_cancel_right] using hw
    · intro p hp
      exact Prod.ext (sub_add_cancel _ _) rfl
    · intro q hq
      exact Prod.ext rfl (add_sub_cancel_right _ _)
  rw [distanceDistribution, hcount, Finset.card_product, Nat.cast_mul, mul_comm,
    mul_div_assoc, div_self hn, mul_one]

end Cslib.CodingTheory
