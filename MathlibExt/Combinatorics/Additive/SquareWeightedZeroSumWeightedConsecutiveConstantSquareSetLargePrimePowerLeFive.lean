/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.SquareWeightedZeroSum
import Mathlib.Data.ZMod.Units
import MathlibExt.NumberTheory.UnitSquareThreeSumset

/-!
# Square-weighted consecutive bound for large even prime powers

For a prime `p ≥ 7` and an even exponent `r ≥ 4`, the square-weighted consecutive constant
modulo `p ^ r` is at most five. A term divisible by `p²` gives a singleton zero sum with
weight `p ^ (r - 2)`. Otherwise every term is a unit or `p` times a unit. Three unit terms
force a full unit-square-weighted zero sum. When there are fewer than three units, scale
the unit terms by `p²` and factor out `p`; at least three resulting coefficients are units.
The full zero sum then has nonzero square weights, since `r ≥ 4`.

## References

* Krishnendu Paul and Shameek Paul, *Square-Weighted Zero-Sum Constants*, Journal of Integer
  Sequences 27 (2024), Article 24.6.6, Theorem 34.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Square-weighted consecutive constant of $p^r$ for prime $p \ge 7$ and even $r \ge 4$ is at
most five.** Let $p \ge 7$ be a prime and $r \ge 4$ an even natural number. Write $S(p^r)$ for the
set of nonzero squares in $\mathbb{Z}_{p^r} = \mathbb{Z}/p^r\mathbb{Z}$ and $C_{S(p^r)}$ for the
$S(p^r)$-weighted consecutive constant of $\mathbb{Z}_{p^r}$. Then $C_{S(p^r)} \le 5$.

Source: Krishnendu Paul and Shameek Paul, *Square-Weighted Zero-Sum Constants*, Journal of Integer
Sequences 27 (2024), Article 24.6.6, Theorem 34. -/
public theorem weightedConsecutiveConstant_squareSet_largePrimePower_le_five
    (p r : ℕ) (hp : p.Prime) (hpSeven : 7 ≤ p) (hrEven : Even r)
    (hrFour : 4 ≤ r) :
    weightedConsecutiveConstant (p ^ r) (squareSet (p ^ r)) ≤ 5 := by
  classical
  let : Fact (1 < p ^ r) := ⟨Nat.one_lt_pow (by omega) hp.one_lt⟩
  apply Nat.sInf_le
  refine mem_weightedConsecutiveDefiningSet.mpr ⟨by decide, fun S => ?_⟩
  have hpow (k : ℕ) (hk : k < r) : (p : ZMod (p ^ r)) ^ k ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff (p ^ k) (p ^ r)).mp
      (by simpa only [Nat.cast_pow] using hz)
    have := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hd
    omega
  have full (a : Fin 5 → ZMod (p ^ r)) (ha : ∀ i, a i ∈ squareSet (p ^ r))
      (hs : ∑ i, a i * S i = 0) :
      HasConsecutiveWeightedZeroSumSubseq (squareSet (p ^ r)) S := by
    refine ⟨Finset.univ, Finset.univ_nonempty, ⟨0, 4, ?_⟩, a, fun i _ => ha i, hs⟩
    ext i
    simp only [Finset.mem_univ, Finset.mem_filter, true_and, true_iff]
    omega
  have factors (i : Fin 5) : ∃ k : ℕ, k ≤ r ∧ ∃ u : ZMod (p ^ r),
      IsUnit u ∧ S i = (p : ZMod (p ^ r)) ^ k * u := by
    obtain ⟨d, hd, u, hu, he⟩ := ZMod.eq_unit_mul_divisor (S i)
    obtain ⟨k, hk, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd
    exact ⟨k, hk, u, hu, by simpa only [Nat.cast_pow, mul_comm] using he⟩
  choose v hv u hu he using factors
  by_cases hlarge : ∃ i, 2 ≤ v i
  · obtain ⟨i, hi⟩ := hlarge
    have hsq : ∃ b : ZMod (p ^ r), (p : ZMod (p ^ r)) ^ (r - 2) = b ^ 2 := by
      obtain ⟨b, hb⟩ := (hrEven.tsub (by decide : Even (2 : ℕ))).isSquare_pow
        (p : ZMod (p ^ r))
      exact ⟨b, by simpa only [pow_two] using hb⟩
    have hz : (p : ZMod (p ^ r)) ^ (r - 2) * S i = 0 := by
      rw [he, ← mul_assoc, ← pow_add]
      rw [ZMod.natCast_pow_eq_zero_of_le p (by omega), zero_mul]
    refine hasConsecutiveWeightedZeroSumSubseq_iff.mpr
      ⟨i, i, le_rfl, fun _ => (p : ZMod (p ^ r)) ^ (r - 2),
        fun _ _ => ⟨hpow _ (by omega), hsq⟩, ?_⟩
    simpa only [Finset.Icc_self, Finset.sum_singleton] using hz
  have hvsmall (i : Fin 5) : v i ≤ 1 := by
    have := not_exists.mp hlarge i
    omega
  let U := Finset.univ.filter fun i : Fin 5 => v i = 0
  let N := Finset.univ.filter fun i : Fin 5 => v i ≠ 0
  have hcard : U.card + N.card = 5 := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => v i = 0)
  by_cases hU : 3 ≤ U.card
  · obtain ⟨a, ha, hs⟩ := unit_square_weighted_zero_sum_prime_power p r 5 hp hpSeven S (by
      apply hU.trans
      apply Finset.card_le_card
      intro i hi
      have hvi := (Finset.mem_filter.mp hi).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simpa [he i, hvi] using hu i)
    apply full a _ hs
    intro i
    obtain ⟨b, hb, heq⟩ := ha i
    exact ⟨heq ▸ (hb.pow 2).ne_zero, b, heq.symm⟩
  have hN : 3 ≤ N.card := by omega
  let y (i : Fin 5) : ZMod (p ^ r) := if v i = 0 then p * S i else u i
  obtain ⟨a, ha, hs⟩ := unit_square_weighted_zero_sum_prime_power p r 5 hp hpSeven y (by
    apply hN.trans
    apply Finset.card_le_card
    intro i hi
    have hvi := (Finset.mem_filter.mp hi).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simpa [y, hvi] using hu i)
  let c (i : Fin 5) : ZMod (p ^ r) := if v i = 0 then (p : ZMod (p ^ r)) ^ 2 else 1
  apply full (fun i => a i * c i)
  · intro i
    obtain ⟨b, hb, heq⟩ := ha i
    by_cases hvi : v i = 0
    · refine ⟨?_, p * b, ?_⟩
      · simp only [c, ite_eq_left hvi, ← heq]
        rw [mul_comm]
        exact fun hz => hpow 2 (by omega) ((hb.pow 2).mul_left_eq_zero.mp hz)
      · simp only [c, ite_eq_left hvi, ← heq, mul_pow, mul_comm]
    · simpa only [c, ite_eq_right hvi, mul_one] using
        (show a i ∈ squareSet (p ^ r) from ⟨heq ▸ (hb.pow 2).ne_zero, b, heq.symm⟩)
  · have hterms (i : Fin 5) : c i * S i = (p : ZMod (p ^ r)) * y i := by
      by_cases hvi : v i = 0
      · simp [c, y, hvi, pow_two, mul_assoc]
      · have hvone : v i = 1 := by have := hvsmall i; omega
        simp [c, y, he i, hvone]
    calc
      ∑ i, (a i * c i) * S i = (p : ZMod (p ^ r)) * ∑ i, a i * y i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [mul_assoc, hterms, mul_left_comm]
      _ = 0 := by rw [hs, mul_zero]

end

end MetaMathlibExt
