/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.InfiniteWord.WordFactorComplexity
public import MathlibExt.Combinatorics.Words.ThueMorseQuarto
import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Factor complexity of the Thue–Morse Quarto word

Every finite Thue–Morse factor occurs in the Quarto word. Place a copy of the entire factor
in a block with even binary logarithm by adding two leading binary ones to its indices. The
new ones do not change the Thue–Morse bits, and Quarto agrees with Thue–Morse on that block.
Counting the factor set as a disjoint union gives the complexity identity at every length.

## References

* John M. Campbell and Benoît Cloitre, *Meta-Automatic Sequences*, Journal of Integer
  Sequences 29 (2026), Article 26.4.1, pp. 1–23, Proposition 8 (p. 7) and Proposition 30
  (pp. 16–17). <https://cs.uwaterloo.ca/journals/JIS/VOL29/Cloitre/cloitre20.pdf>
* `MathlibExt.Combinatorics.InfiniteWord.ThueMorseFactors`: the proof that adding a leading
  one flips a Thue–Morse bit adapts the private lemma `thueMorse_add_two_pow`.
-/

namespace MetaMathlibExt

private theorem thueMorse_flip_high_bit {x k : ℕ} (hx : x < 2 ^ k) :
    thueMorse (x + 2 ^ k) = !thueMorse x := by
  let d := (Nat.digits 2 x).length
  have hd : d ≤ k := (Nat.digits_length_le_iff (by decide) x).2 hx
  have hdigits := Nat.digits_append_zeroes_append_digits
    (b := 2) (k := k - d) (m := 1) (n := x) (by decide) (by decide)
  rw [show (Nat.digits 2 x).length + (k - d) = k from Nat.add_sub_of_le hd, Nat.mul_one]
    at hdigits
  have hcount : (Nat.digits 2 (x + 2 ^ k)).count 1 = (Nat.digits 2 x).count 1 + 1 := by
    rw [← hdigits]
    simp [List.count_append, List.count_replicate]
  have hparity : ((Nat.digits 2 x).count 1 + 1) % 2 = 1 ↔
      ¬ (Nat.digits 2 x).count 1 % 2 = 1 := by omega
  simp only [thueMorse, hcount, hparity]
  by_cases h : (Nat.digits 2 x).count 1 % 2 = 1 <;> simp [h]

private theorem thueMorse_factorSet_subset_quarto (n : ℕ) :
    InfiniteWord.factorSet thueMorse n ⊆ InfiniteWord.factorSet thueMorseQuarto n := by
  intro v hv
  obtain ⟨s, rfl⟩ := InfiniteWord.mem_factorSet.mp hv
  let d := (Nat.digits 2 (s + n)).length
  let k := 2 * d + 1
  have hk : s + n < 2 ^ k :=
    (Nat.lt_base_pow_length_digits (by decide)).trans_le
      (Nat.pow_le_pow_right (by decide) (show d ≤ k by dsimp [k]; omega))
  apply InfiniteWord.mem_factorSet.mpr
  refine ⟨s + (2 ^ k + 2 ^ (k + 1)), ?_⟩
  funext i
  simp only [InfiniteWord.factor_apply]
  rw [show s + (2 ^ k + 2 ^ (k + 1)) + (i : ℕ) =
    (s + (i : ℕ) + 2 ^ k) + 2 ^ (k + 1) by ac_rfl]
  have hi : s + (i : ℕ) < 2 ^ k := (Nat.add_lt_add_left i.isLt s).trans hk
  have hmid : s + (i : ℕ) + 2 ^ k < 2 ^ (k + 1) := by
    rw [pow_succ (2 : ℕ) k]
    omega
  have hlog : Nat.log 2 (s + (i : ℕ) + 2 ^ k + 2 ^ (k + 1)) = k + 1 := by
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · omega
    · rw [pow_succ (2 : ℕ) (k + 1)]
      omega
  have hparity : (k + 1) % 2 = 0 := by dsimp [k]; omega
  rw [thueMorseQuarto_eq_xor, hlog, hparity, thueMorse_flip_high_bit hmid,
    thueMorse_flip_high_bit hi]
  simp

/-- **Factor complexity of the Thue–Morse Quarto word versus Thue–Morse.** Let $\mathcal{Q}$ be
the Thue–Morse Quarto sequence and $t$ the Thue–Morse sequence, with factor complexities
$p_{\mathcal{Q}}$ and $p_t$. For every natural number $n$, let $J_n$ be the set of length-$n$
factors of $\mathcal{Q}$ that are not factors of $t$. Then $p_{\mathcal{Q}}(n) = p_t(n) + |J_n|$.

Source: John M. Campbell and Benoît Cloitre, *Meta-Automatic Sequences*, Journal of
Integer Sequences 29 (2026), Article 26.4.1, Proposition 30 (`jis-2026-26.4.1-prop-30`). -/
public theorem thueMorseQuarto_complexity_eq (n : ℕ) :
    wordFactorComplexity thueMorseQuarto n = wordFactorComplexity thueMorse n +
      (InfiniteWord.factorSet thueMorseQuarto n \ InfiniteWord.factorSet thueMorse n).ncard := by
  rw [wordFactorComplexity, wordFactorComplexity, Nat.add_comm]
  exact (Set.ncard_sdiff_add_ncard_of_subset (thueMorse_factorSet_subset_quarto n)
    (InfiniteWord.finite_factorSet thueMorseQuarto n)).symm

end MetaMathlibExt
