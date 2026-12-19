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
linear code, the bijection `(x, y) ↦ (y, x - y)` identifies the fiber over each codeword with
codewords of the specified weight. Only diagonal pairs contribute at distance zero. The pairwise
condition in the minimum-distance criterion is vacuous for an empty or singleton code.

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

/-- The distance distribution of a finite binary code `C` at `i` is the rational count of
ordered codeword pairs at Hamming distance `i`, divided by `C.card`. Every coefficient of the
empty code is zero.

Source: P. Delsarte, *An algebraic approach to the association schemes of coding theory* (1973),
inner distribution in the Hamming scheme; J. I. Hall, *Notes on Coding Theory*, §9.1, distance
enumerator. The empty-code clause is derived here from division by zero in `ℚ`. -/
def distanceDistribution (C : Finset (Fin n → ZMod 2)) (i : ℕ) : ℚ :=
  (((C ×ˢ C).filter fun p => hammingDist p.1 p.2 = i).card : ℚ) / C.card

/-- Every coefficient of the distance distribution of a finite binary code `C` is nonnegative.

Source: P. Delsarte, *An algebraic approach to the association schemes of coding theory* (1973),
inner distribution; see the normalized count in J. I. Hall, *Notes on Coding Theory*, §9.1.
The empty-code case is derived here. -/
theorem distanceDistribution_nonneg (C : Finset (Fin n → ZMod 2)) (i : ℕ) :
    0 ≤ distanceDistribution C i :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private theorem card_dist_zero (C : Finset (Fin n → ZMod 2)) :
    ((C ×ˢ C).filter fun p => hammingDist p.1 p.2 = 0).card = C.card := by
  simpa only [hammingDist_eq_zero, ← Finset.diag_eq_filter] using (Finset.diag_card C)

/-- For a nonempty finite binary code `C`, the distance distribution at zero is one.

Source: P. Delsarte, *An algebraic approach to the association schemes of coding theory* (1973),
inner distribution; see the normalized count in J. I. Hall, *Notes on Coding Theory*, §9.1. -/
theorem distanceDistribution_zero (C : Finset (Fin n → ZMod 2)) (hC : C.Nonempty) :
    distanceDistribution C 0 = 1 := by
  have hn : (C.card : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hC.card_pos
  rw [distanceDistribution, card_dist_zero, div_self hn]

/-- For a finite binary code `C` of length `n`, the distance distribution summed over
`0, …, n` equals the number of codewords, including when `C` is empty.

Source: P. Delsarte, *An algebraic approach to the association schemes of coding theory* (1973),
inner distribution; see the distance enumerator in J. I. Hall, *Notes on Coding Theory*, §9.1.
The empty-code case is derived here. -/
theorem sum_distanceDistribution (C : Finset (Fin n → ZMod 2)) :
    ∑ i ∈ Finset.range (n + 1), distanceDistribution C i = (C.card : ℚ) := by
  have h : (C ×ˢ C).card = ∑ i ∈ Finset.range (n + 1),
      ((C ×ˢ C).filter fun p => hammingDist p.1 p.2 = i).card :=
    Finset.card_eq_sum_card_fiberwise (fun p _ => Finset.mem_range.mpr <|
      Nat.lt_succ_of_le (by simpa using (hammingDist_le_card_fintype (x := p.1) (y := p.2))))
  simp only [distanceDistribution, div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum, ← h,
    Finset.card_product, Nat.cast_mul]
  exact mul_self_mul_inv _

private theorem distanceDistribution_eq_zero_iff (C : Finset (Fin n → ZMod 2)) (i : ℕ) :
    distanceDistribution C i = 0 ↔ ∀ p ∈ C ×ˢ C, hammingDist p.1 p.2 ≠ i := by
  rw [distanceDistribution, div_eq_zero_iff, Nat.cast_eq_zero, Nat.cast_eq_zero,
    Finset.card_filter_eq_zero_iff]
  constructor
  · rintro (h | h)
    · exact h
    · have he : C = ∅ := Finset.card_eq_zero.mp h
      simp [he]
  · exact Or.inl

/-- The distance distribution of a finite binary code `C` vanishes at every positive distance
below `d` if and only if every pair of distinct codewords has Hamming distance at least `d`.

Source: P. Delsarte, *An algebraic approach to the association schemes of coding theory* (1973),
inner distribution; see the distance enumerator in J. I. Hall, *Notes on Coding Theory*, §9.1.
The empty-code case is derived here. -/
theorem distanceDistribution_vanish_iff (C : Finset (Fin n → ZMod 2)) (d : ℕ) :
    (∀ i, 0 < i → i < d → distanceDistribution C i = 0) ↔
      ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y := by
  constructor
  · intro h x hx y hy hne
    by_contra! hlt
    have hp : 0 < hammingDist x y := Nat.pos_of_ne_zero (fun h0 => hne (hammingDist_eq_zero.mp h0))
    exact (distanceDistribution_eq_zero_iff C _).mp (h _ hp hlt) (x, y)
      (Finset.mem_product.mpr ⟨hx, hy⟩) rfl
  · intro h i hi hid
    refine (distanceDistribution_eq_zero_iff C i).mpr ?_
    intro p hp hd
    have hp' := Finset.mem_product.mp hp
    have hne : p.1 ≠ p.2 := fun he => hi.ne' (hd.symm.trans (hammingDist_eq_zero.mpr he))
    exact (not_le_of_gt hid) (hd ▸ h p.1 hp'.1 p.2 hp'.2 hne)

/-- If the finite set `S` consists of exactly the codewords of a binary linear code `C`, the
distance distribution of `S` at `i` is the number of codewords in `S` of Hamming weight `i`.

Source: F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes* (1977),
"Dual Codes and Their Weight Distribution"; J. I. Hall, *Notes on Coding Theory*, §9.1, equality
of the distance and weight enumerators for linear codes. -/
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
