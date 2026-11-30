/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.SquareWeightedZeroSum
import Mathlib.Algebra.BigOperators.Fin

/-!
# Consecutive square-weighted zero sums modulo odd powers of two

For an odd natural number $r$, every two terms modulo $2^r$ contain a nonempty consecutive block
with a nonzero-square-weighted sum of zero. The same weight $2^{r-1} = (2^{(r-1)/2})^2$ works at
every selected position: take an even term if there is one, or both terms if both are odd.

## References

* Krishnendu Paul and Shameek Paul, *Square-Weighted Zero-Sum Constants*, Journal of Integer
  Sequences 27 (2024), Article 24.6.6, pp. 1–16, Theorem 23 (p. 9), using the scaling step
  of Lemma 9 (p. 5). At modulus two the only nonzero square is $1$, so no lifting of unit
  squares is needed.
-/

namespace MetaMathlibExt

/-- **Consecutive square-weighted constant of an odd power of two is at most two.** For every
odd natural number $r$, the consecutive $S(2^r)$-weighted zero-sum constant satisfies
$C_{S(2^r)} \le 2$, where $S(2^r)$ is the set of nonzero squares of $\mathbb{Z}/2^r\mathbb{Z}$.

Source: Krishnendu Paul and Shameek Paul, *Square-Weighted Zero-Sum Constants*, Journal of Integer
Sequences 27 (2024), Article 24.6.6, Theorem 23. -/
public theorem weightedConsecutiveConstant_squareSet_odd_twoPower_le_two (r : ℕ)
    (hrOdd : Odd r) :
    weightedConsecutiveConstant (2 ^ r) (squareSet (2 ^ r)) ≤ 2 := by
  obtain ⟨a, rfl⟩ : ∃ a : ℕ, r = 2 * a + 1 := hrOdd
  set n : ℕ := 2 ^ (2 * a + 1)
  let d : ℕ := 2 ^ (2 * a)
  have hn : n = d * 2 := pow_succ _ _
  have hd : 0 < d := pow_pos (by decide : 0 < (2 : ℕ)) _
  have : NeZero n := ⟨by rw [hn]; exact mul_ne_zero hd.ne' (by decide)⟩
  let w : ZMod n := d
  have hw : w ∈ squareSet n := by
    refine mem_squareSet_iff.mpr ⟨?_, (2 : ZMod n) ^ a, ?_⟩
    · change (d : ZMod n) ≠ 0
      rw [ne_eq, ZMod.natCast_eq_zero_iff, hn]
      exact Nat.not_dvd_of_pos_of_lt hd (by omega)
    · simp only [w, d, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, Nat.mul_comm 2 a]
  -- Multiplying any even representative by the weight gives a multiple of the modulus.
  have hmul {t : ℕ} (ht : 2 ∣ t) : w * (t : ZMod n) = 0 := by
    change (d : ZMod n) * (t : ZMod n) = 0
    rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff, hn]
    exact Nat.mul_dvd_mul_left d ht
  apply Nat.sInf_le
  refine mem_weightedConsecutiveDefiningSet.mpr ⟨by decide, fun S => ?_⟩
  have hsingle (i : Fin 2) (hi : 2 ∣ (S i).val) :
      HasConsecutiveWeightedZeroSumSubseq (squareSet n) S := by
    refine hasConsecutiveWeightedZeroSumSubseq_iff.mpr
      ⟨i, i, le_rfl, fun _ => w, fun _ _ => hw, ?_⟩
    simpa only [Finset.Icc_self, Finset.sum_singleton, ZMod.natCast_zmod_val] using hmul hi
  by_cases h₀ : 2 ∣ (S 0).val
  · exact hsingle 0 h₀
  by_cases h₁ : 2 ∣ (S 1).val
  · exact hsingle 1 h₁
  have hsum : 2 ∣ (S 0).val + (S 1).val := by omega
  refine hasConsecutiveWeightedZeroSumSubseq_iff.mpr
    ⟨0, 1, by decide, fun _ => w, fun _ _ => hw, ?_⟩
  rw [show Finset.Icc (0 : Fin 2) 1 = Finset.univ from by decide, Fin.sum_univ_two, ← mul_add]
  simpa only [Nat.cast_add, ZMod.natCast_zmod_val] using hmul hsum

end MetaMathlibExt
