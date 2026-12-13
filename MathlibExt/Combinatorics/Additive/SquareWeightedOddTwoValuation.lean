/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.SquareWeightedZeroSum
public import MathlibExt.Combinatorics.Additive.WeightedDavenport
import Mathlib.Algebra.BigOperators.Fin

/-!
# Square-weighted constants at odd two-adic valuation

For a positive even natural number $n$ with odd $2$-adic valuation, the residue of $n/2$ is a
nonzero square. It gives a weighted zero sum on an even entry of a pair, or on the whole pair
if both entries are odd. The singleton $(1)$ has no nonzero-square-weighted zero sum, so both
the Davenport constant with the natural representatives of the nonzero squares as weights and
the consecutive constant for the nonzero squares equal $2$.

## References

* Krishnendu Paul and Shameek Paul, *Square-Weighted Zero-Sum Constants*, Journal of Integer
  Sequences 27 (2024), Article 24.6.6, pp. 1–16, Corollary 24 (p. 9). The paper obtains the
  consecutive bound from Corollary 8 and Theorem 23, with Theorem 23 using Lemma 9. Here the
  weight $n/2$ proves the bound directly in the full modulus.
-/

namespace MetaMathlibExt

/-- **Square-weighted constants of numbers with odd $2$-adic valuation.** Let $n$ be an even
natural number for which the exponent of $2$ in its prime factorization is odd, taking that
exponent to be $0$ at $n=0$. Thus $n>0$. Let $S(n)$ be the set of
nonzero squares in $\mathbb{Z}_n$. Then the $S(n)$-weighted Davenport constant of
$\mathbb{Z}_n$, with weights the representatives in $\{0, \dots, n - 1\}$ of the elements of
$S(n)$, equals $2$. Moreover, some positive length $k$ forces every sequence of length $k$ in
$\mathbb{Z}_n$ to have a non-empty consecutive $S(n)$-weighted zero-sum subsequence, and the
least such length, the consecutive constant $C_{S(n)}$, equals $2$.

Source: Krishnendu Paul and Shameek Paul, *Square-Weighted Zero-Sum Constants*, Journal of Integer
Sequences 27 (2024), Article 24.6.6, Corollary 24. -/
public theorem squareSet_constants_odd_twoValuation (n : ℕ)
    (hnEven : Even n) (hvalOdd : Odd (n.factorization 2)) :
    (weightedConsecutiveDefiningSet n (squareSet n)).Nonempty ∧
      weightedDavenport (zmodWeightReps (squareSet n)) (ZMod n) = 2 ∧
      weightedConsecutiveConstant n (squareSet n) = 2 := by
  classical
  have hn : 0 < n := by
    apply Nat.pos_of_ne_zero
    intro h
    exact Nat.not_odd_zero
      (by simpa only [h, Nat.factorization_zero, Finsupp.zero_apply] using hvalOdd)
  let : NeZero n := ⟨hn.ne'⟩
  have hn₂ : 2 ≤ n := by obtain ⟨k, hk⟩ := hnEven; omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, n.factorization 2 = 2 * j + 1 := hvalOdd
  let m := n / 2 ^ n.factorization 2
  let d := 2 ^ (2 * j) * m
  have hnd : n = 2 * d := calc
    n = 2 ^ n.factorization 2 * m := (Nat.ordProj_mul_ordCompl_eq_self n 2).symm
    _ = 2 * d := by rw [hj, pow_succ]; dsimp [d]; ac_rfl
  let w : ZMod n := d
  have hwEven {a : ℕ} (ha : 2 ∣ a) : w * (a : ZMod n) = 0 := by
    change (d : ZMod n) * (a : ZMod n) = 0
    rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff, hnd, mul_comm d a]
    exact Nat.mul_dvd_mul_right ha d
  have hwt : w * 2 = 0 := by exact_mod_cast hwEven (dvd_refl 2)
  have hw : w ∈ squareSet n := by
    have hm : ¬2 ∣ m := Nat.not_dvd_ordCompl Nat.prime_two hn.ne'
    obtain ⟨k, hk⟩ : ∃ k : ℕ, m = 2 * k + 1 := ⟨m / 2, by omega⟩
    have hmCast : (m : ZMod n) = 2 * (k : ZMod n) + 1 := by
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
        congrArg (fun a : ℕ => (a : ZMod n)) hk
    refine mem_squareSet_iff.mpr ⟨?_, (2 : ZMod n) ^ j * (m : ZMod n), ?_⟩
    · change (d : ZMod n) ≠ 0
      rw [ne_eq, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    · calc
        w = w * (m : ZMod n) := by
          rw [hmCast, mul_add, ← mul_assoc, hwt, zero_mul, zero_add, mul_one]
        _ = ((2 : ZMod n) ^ j * (m : ZMod n)) ^ 2 := by
          simp only [w, d, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
          rw [Nat.mul_comm 2 j, pow_mul, mul_pow, pow_two (m : ZMod n)]
          ac_rfl
  have hd : d ∈ zmodWeightReps (squareSet n) := mem_zmodWeightReps.mpr ⟨by omega, hw⟩
  -- Use the same constant weight on either an even entry or the entire pair.
  have pairBlock (S : Fin 2 → ZMod n) : ∃ i j : Fin 2, i ≤ j ∧
      ∑ k ∈ Finset.Icc i j, w * S k = 0 := by
    by_cases h₀ : 2 ∣ (S 0).val
    · exact ⟨0, 0, le_rfl, by simpa using hwEven h₀⟩
    by_cases h₁ : 2 ∣ (S 1).val
    · exact ⟨1, 1, le_rfl, by simpa using hwEven h₁⟩
    refine ⟨0, 1, by decide, ?_⟩
    rw [show Finset.Icc (0 : Fin 2) 1 = Finset.univ by decide, Fin.sum_univ_two, ← mul_add]
    simpa only [Nat.cast_add, ZMod.natCast_zmod_val] using
      hwEven (show 2 ∣ (S 0).val + (S 1).val by omega)
  have hTwo : 2 ∈ weightedConsecutiveDefiningSet n (squareSet n) := by
    refine mem_weightedConsecutiveDefiningSet.mpr ⟨by decide, fun S => ?_⟩
    obtain ⟨i, j, hij, hsum⟩ := pairBlock S
    exact hasConsecutiveWeightedZeroSumSubseq_iff.mpr
      ⟨i, j, hij, fun _ => w, fun _ _ => hw, hsum⟩
  refine ⟨⟨2, hTwo⟩, ?_, (weightedConsecutiveConstant_eq_iff_isLeast (by decide)).mpr ⟨hTwo, ?_⟩⟩
  · apply le_antisymm
    · change weightedDavenport (zmodWeightReps (squareSet n)) (ZMod n) ≤ ((2 : ℕ) : ℕ∞)
      apply weightedDavenport_le
      intro s hs
      let S (i : Fin 2) := s.get (finCongr hs.symm i)
      obtain ⟨i, j, hij, hsum⟩ := pairBlock S
      let e : Fin 2 ↪ Fin s.length := (finCongr hs.symm).toEmbedding
      let I := Finset.Icc i j
      have hI : I.Nonempty := ⟨i, Finset.mem_Icc.mpr ⟨le_rfl, hij⟩⟩
      refine not_isWeightedZeroSumFree_iff.mpr ⟨I.map e, hI.map, fun _ => d, fun _ _ => hd, ?_⟩
      rw [Finset.sum_map]
      simp only [nsmul_eq_mul]
      exact hsum
    · have hfree : IsWeightedZeroSumFree (zmodWeightReps (squareSet n)) [(1 : ZMod n)] := by
        by_contra h
        obtain ⟨I, hI, a, ha, hsum⟩ := not_isWeightedZeroSumFree_iff.mp h
        obtain ⟨i, hi⟩ := hI
        have hIsingle : I = {i} := by
          ext x
          have hxi : x = i := @Subsingleton.elim (Fin 1) inferInstance x i
          rw [hxi]
          simp [hi]
        have hai := (mem_squareSet_iff.mp (mem_zmodWeightReps.mp (ha i hi)).2).1
        exact hai (by simpa [hIsingle, nsmul_eq_mul] using hsum)
      exact (ENat.add_one_le_iff (by simp : (1 : ℕ∞) ≠ ⊤)).mpr (lt_weightedDavenport hfree)
  · intro k hk
    obtain ⟨hk₀, hk⟩ := mem_weightedConsecutiveDefiningSet.mp hk
    by_contra! h
    obtain rfl : k = 1 := by omega
    obtain ⟨i, j, _, a, ha, hsum⟩ := hasConsecutiveWeightedZeroSumSubseq_iff.mp (hk fun _ => 1)
    have hij : j = i := Subsingleton.elim ..
    subst j
    have hai := (mem_squareSet_iff.mp (ha i (by simp))).1
    exact hai (by simpa using hsum)

end MetaMathlibExt
