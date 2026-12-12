/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.InfiniteWord.WordFactorComplexity
public import MathlibExt.Combinatorics.Words.ThueMorseQuarto
import MathlibExt.Combinatorics.Words.ThueMorseQuartoFactors
import MathlibExt.Combinatorics.Words.MetaAutomaticSequencesThueMorseQuartoComplexityFormula

/-!
# Factor complexity of the Thue–Morse Quarto word at powers of two

At lengths at least five, even and odd factors of a doubled binary word have disjoint
encodings when its source has no three consecutive equal bits. Thue–Morse is its own
doubling, which gives a recurrence for its complexity and, from the values at 16 and 17, its
complexity at powers of two. The Quarto value at powers of two is the first clause of
`thueMorseQuarto_complexity_formula`, and the existing complexity identity then counts the
factors absent from Thue–Morse.

Source: John M. Campbell and Benoît Cloitre, *Meta-Automatic Sequences*, Journal of
Integer Sequences 29 (2026), Article 26.4.1, Theorem 31 (`jis-2026-26.4.1-thm-31`).
-/

namespace MetaMathlibExt

private def doubleWord (w : ℕ → Bool) (i : ℕ) : Bool :=
  if i % 2 = 0 then w (i / 2) else !w (i / 2)

private def encode (n b : ℕ) (w : Fin ((n + b + 1) / 2) → Bool) : Fin n → Bool :=
  fun j => if (j.val + b) % 2 = 0 then w ⟨(j.val + b) / 2, by omega⟩
    else !w ⟨(j.val + b) / 2, by omega⟩

private theorem encode_injective (n b : ℕ) (hn : 0 < n) (hb : b ≤ 1) :
    Function.Injective (encode n b) := by
  intro u v h
  funext i
  by_cases hi : i.val = 0
  · have hz : i = ⟨0, by omega⟩ := Fin.ext hi
    rw [hz]
    have h0 := congrFun h ⟨0, hn⟩
    obtain rfl | rfl : b = 0 ∨ b = 1 := by omega
    · simpa [encode, hi] using h0
    · simpa [encode, hi] using h0
  · let j : Fin n := ⟨2 * i.val - b, by omega⟩
    have hj : j.val + b = 2 * i.val := by dsimp [j]; omega
    have hh := congrFun h j
    simpa [encode, hj] using hh

private theorem factor_double (w : ℕ → Bool) (n s b : ℕ) :
    InfiniteWord.factor (doubleWord w) n (2 * s + b) =
      encode n b (InfiniteWord.factor w ((n + b + 1) / 2) s) := by
  funext j
  have hdiv : (2 * s + b + j.val) / 2 = s + (j.val + b) / 2 := by omega
  have hmod : (2 * s + b + j.val) % 2 = (j.val + b) % 2 := by omega
  simp only [InfiniteWord.factor_apply, doubleWord, encode, hdiv, hmod]

private theorem factorSet_double (w : ℕ → Bool) (n : ℕ) :
    InfiniteWord.factorSet (doubleWord w) n =
      encode n 0 '' InfiniteWord.factorSet w ((n + 1) / 2) ∪
        encode n 1 '' InfiniteWord.factorSet w ((n + 2) / 2) := by
  ext v
  constructor
  · rintro ⟨s, rfl⟩
    obtain h | h : s = 2 * (s / 2) ∨ s = 2 * (s / 2) + 1 := by omega
    · left
      refine ⟨InfiniteWord.factor w ((n + 1) / 2) (s / 2), ⟨s / 2, rfl⟩, ?_⟩
      conv_rhs => rw [h]
      simpa using (factor_double w n (s / 2) 0).symm
    · right
      refine ⟨InfiniteWord.factor w ((n + 2) / 2) (s / 2), ⟨s / 2, rfl⟩, ?_⟩
      conv_rhs => rw [h]
      exact (factor_double w n (s / 2) 1).symm
  · rintro (⟨u, ⟨s, rfl⟩, rfl⟩ | ⟨u, ⟨s, rfl⟩, rfl⟩)
    · exact ⟨2 * s, by simpa using factor_double w n s 0⟩
    · exact ⟨2 * s + 1, factor_double w n s 1⟩

private theorem images_disjoint (w : ℕ → Bool)
    (hw : ∀ s, ¬(w s = w (s + 1) ∧ w (s + 1) = w (s + 2)))
    (n : ℕ) (hn : 5 ≤ n) :
    Disjoint (encode n 0 '' InfiniteWord.factorSet w ((n + 1) / 2))
      (encode n 1 '' InfiniteWord.factorSet w ((n + 2) / 2)) := by
  apply Set.disjoint_left.mpr
  rintro v ⟨u, ⟨s, rfl⟩, rfl⟩ ⟨z, hz, h⟩
  have h1 := congrFun h ⟨1, by omega⟩
  have h2 := congrFun h ⟨2, by omega⟩
  have h3 := congrFun h ⟨3, by omega⟩
  have h4 := congrFun h ⟨4, by omega⟩
  simp only [encode, Nat.add_zero, Nat.reduceAdd, Nat.reduceMod, Nat.reduceDiv,
    Nat.one_ne_zero, ite_true, ite_false, InfiniteWord.factor_apply] at h1 h2 h3 h4
  apply hw s
  constructor
  · have hh := congrArg Bool.not h1
    simpa only [Bool.not_not] using hh.symm.trans h2
  · have hh := congrArg Bool.not h3
    simpa only [Bool.not_not] using hh.symm.trans h4

private theorem complexity_double (w : ℕ → Bool)
    (hw : ∀ s, ¬(w s = w (s + 1) ∧ w (s + 1) = w (s + 2)))
    (n : ℕ) (hn : 5 ≤ n) :
    wordFactorComplexity (doubleWord w) n =
      wordFactorComplexity w ((n + 1) / 2) + wordFactorComplexity w ((n + 2) / 2) := by
  unfold wordFactorComplexity
  rw [factorSet_double, Set.ncard_union_eq (images_disjoint w hw n hn)]
  rw [Set.ncard_image_of_injective _ (encode_injective n 0 (by omega) (by omega)),
    Set.ncard_image_of_injective _ (encode_injective n 1 (by omega) (by omega))]

private theorem no_triple_of_pairs (w : ℕ → Bool)
    (hw : ∀ i, w (2 * i + 1) = !w (2 * i)) (s : ℕ) :
    ¬(w s = w (s + 1) ∧ w (s + 1) = w (s + 2)) := by
  rintro ⟨h0, h1⟩
  obtain h | h : s = 2 * (s / 2) ∨ s = 2 * (s / 2) + 1 := by omega
  · have hp := hw (s / 2)
    rw [← h] at hp
    rw [← h0] at hp
    cases hs : w s <;> simp [hs] at hp
  · have hp := hw (s / 2 + 1)
    rw [show 2 * (s / 2 + 1) = s + 1 by omega,
      show s + 1 + 1 = s + 2 by omega, ← h1] at hp
    cases hs : w (s + 1) <;> simp [hs] at hp

private theorem thue_is_double : thueMorse = doubleWord thueMorse := by
  funext i
  obtain h | h : i = 2 * (i / 2) ∨ i = 2 * (i / 2) + 1 := by omega
  · have hm : i % 2 = 0 := by omega
    simp only [doubleWord, hm, ite_true]
    conv_lhs => rw [h]
    exact thueMorse_double (i / 2)
  · have hm : i % 2 ≠ 0 := by omega
    simp only [doubleWord, hm, ite_false]
    conv_lhs => rw [h]
    exact thueMorse_double_add_one (i / 2)

private theorem thue_no_triple (s : ℕ) :
    ¬(thueMorse s = thueMorse (s + 1) ∧ thueMorse (s + 1) = thueMorse (s + 2)) :=
  no_triple_of_pairs thueMorse (fun i => by
    rw [thueMorse_double_add_one, thueMorse_double]) s

private def admissible (n : ℕ) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun v => ∀ j : Fin (n - 2),
    ¬(v ⟨j.val, by omega⟩ = v ⟨j.val + 1, by omega⟩ ∧
      v ⟨j.val + 1, by omega⟩ = v ⟨j.val + 2, by omega⟩)

private theorem small_complexity (w : ℕ → Bool)
    (hw : ∀ s, ¬(w s = w (s + 1) ∧ w (s + 1) = w (s + 2))) (n c : ℕ)
    (hcover : ∀ v ∈ admissible n,
      v ∈ (Finset.range 32).image (InfiniteWord.factor w n))
    (hcard : (admissible n).card = c) : wordFactorComplexity w n = c := by
  have he : InfiniteWord.factorSet w n = (admissible n : Set (Fin n → Bool)) := by
    ext v
    constructor
    · rintro ⟨s, rfl⟩
      simp only [Finset.mem_coe, admissible, Finset.mem_filter, Finset.mem_univ, true_and]
      intro j
      simpa only [InfiniteWord.factor_apply, Nat.add_assoc] using hw (s + j.val)
    · intro hv
      obtain ⟨s, _, hs⟩ := Finset.mem_image.mp (hcover v hv)
      exact ⟨s, hs⟩
  simpa only [wordFactorComplexity, he, Set.ncard_coe_finset] using hcard

private theorem thue_three : wordFactorComplexity thueMorse 3 = 6 := by
  apply small_complexity thueMorse thue_no_triple 3 6
  · decide +kernel
  · decide +kernel

private theorem thue_four : wordFactorComplexity thueMorse 4 = 10 := by
  apply small_complexity thueMorse thue_no_triple 4 10
  · decide +kernel
  · decide +kernel

private theorem thue_five : wordFactorComplexity thueMorse 5 = 12 := by
  conv_lhs => rw [thue_is_double]
  rw [complexity_double thueMorse thue_no_triple 5 (by decide)]
  simpa using congrArg (fun m => m + m) thue_three

private theorem thue_sixteen : wordFactorComplexity thueMorse 16 = 46 := by
  have h8 : wordFactorComplexity thueMorse 8 = 22 := by
    conv_lhs => rw [thue_is_double]
    rw [complexity_double thueMorse thue_no_triple 8 (by decide)]
    simpa using congrArg₂ Nat.add thue_four thue_five
  have h9 : wordFactorComplexity thueMorse 9 = 24 := by
    conv_lhs => rw [thue_is_double]
    rw [complexity_double thueMorse thue_no_triple 9 (by decide)]
    simpa using congrArg (fun m => m + m) thue_five
  conv_lhs => rw [thue_is_double]
  rw [complexity_double thueMorse thue_no_triple 16 (by decide)]
  norm_num only
  rw [h8, h9]

private theorem thue_seventeen : wordFactorComplexity thueMorse 17 = 48 := by
  have h9 : wordFactorComplexity thueMorse 9 = 24 := by
    conv_lhs => rw [thue_is_double]
    rw [complexity_double thueMorse thue_no_triple 9 (by decide)]
    simpa using congrArg (fun m => m + m) thue_five
  conv_lhs => rw [thue_is_double]
  rw [complexity_double thueMorse thue_no_triple 17 (by decide)]
  norm_num only
  rw [h9]

private theorem thue_recurrence (n : ℕ) (hn : 16 ≤ n) :
    wordFactorComplexity thueMorse (2 * n) =
        wordFactorComplexity thueMorse n + wordFactorComplexity thueMorse (n + 1) ∧
      wordFactorComplexity thueMorse (2 * n + 1) =
        2 * wordFactorComplexity thueMorse (n + 1) := by
  have h0 : (2 * n + 1) / 2 = n := by omega
  have h1 : (2 * n + 2) / 2 = n + 1 := by omega
  have h2 : (2 * n + 1 + 1) / 2 = n + 1 := by omega
  have h3 : (2 * n + 1 + 2) / 2 = n + 1 := by omega
  constructor
  · conv_lhs => rw [thue_is_double]
    rw [complexity_double thueMorse thue_no_triple (2 * n) (by omega), h0, h1]
  · conv_lhs => rw [thue_is_double]
    rw [complexity_double thueMorse thue_no_triple (2 * n + 1) (by omega), h2, h3]
    omega

private theorem dyadic_values (p : ℕ → ℕ) (c : ℕ)
    (hrec : ∀ n, 16 ≤ n → p (2 * n) = p n + p (n + 1) ∧
      p (2 * n + 1) = 2 * p (n + 1))
    (h0 : p 16 + 2 = c) (h1 : p 17 = c) (k : ℕ) (hk : 4 ≤ k) :
    p (2 ^ k) + 2 = c * 2 ^ (k - 4) ∧ p (2 ^ k + 1) = c * 2 ^ (k - 4) := by
  induction k, hk using Nat.le_induction with
  | base => simpa using And.intro h0 h1
  | succ k hk ih =>
    have hpow : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    have hr := hrec (2 ^ k) (by simpa using hpow)
    have he : k + 1 - 4 = k - 4 + 1 := by omega
    constructor
    · rw [pow_succ, Nat.mul_comm (2 ^ k) 2, he, pow_succ, ← Nat.mul_assoc, hr.1]
      omega
    · rw [pow_succ, Nat.mul_comm (2 ^ k) 2, he, pow_succ, ← Nat.mul_assoc, hr.2]
      omega

private theorem dyadic_scale (k c : ℕ) (hk : 4 ≤ k) :
    (4 * c) * 2 ^ (k - 4) = c * 2 ^ (k - 2) := by
  have he : k - 2 = k - 4 + 2 := by omega
  rw [he, pow_add, Nat.mul_comm (2 ^ (k - 4)) (2 ^ 2), ← Nat.mul_assoc]
  norm_num only [Nat.reducePow]
  rw [Nat.mul_comm 4 c]

@[expose] public section
/-- **Factor complexity of the Thue–Morse Quarto word at powers of two.** Let $\mathcal{Q}$ be
the Thue–Morse Quarto sequence and $t$ the Thue–Morse sequence, with factor complexities
$p_{\mathcal{Q}}$ and $p_t$, and for a natural number $n$ let $J_n$ be the set of length-$n$
factors of $\mathcal{Q}$ that are not factors of $t$. Then for every natural number $k \ge 4$,
$p_{\mathcal{Q}}(2^k) = 13 \cdot 2^{k-2} - 2$, $p_{\mathcal{Q}}(2^k) = p_t(2^k) + 2^{k-2}$ and
$|J_{2^k}| = 2^{k-2}$.

Source: John M. Campbell and Benoît Cloitre, *Meta-Automatic Sequences*, Journal of
Integer Sequences 29 (2026), Article 26.4.1, Theorem 31 (`jis-2026-26.4.1-thm-31`). -/
public theorem thueMorseQuarto_complexity_two_pow (k : ℕ) (hk : 4 ≤ k) :
    wordFactorComplexity thueMorseQuarto (2 ^ k) = 13 * 2 ^ (k - 2) - 2 ∧
      wordFactorComplexity thueMorseQuarto (2 ^ k) =
        wordFactorComplexity thueMorse (2 ^ k) + 2 ^ (k - 2) ∧
      (InfiniteWord.factorSet thueMorseQuarto (2 ^ k) \
        InfiniteWord.factorSet thueMorse (2 ^ k)).ncard = 2 ^ (k - 2)
    := by
  have h16 : 16 ≤ 2 ^ k := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hlog : Nat.log 2 (2 ^ k) = k := Nat.log_pow (by decide) k
  have hQ := (thueMorseQuarto_complexity_formula (2 ^ k) h16).1 (by rw [hlog])
  rw [hlog] at hQ
  have hq : wordFactorComplexity thueMorseQuarto (2 ^ k) + 2 = 13 * 2 ^ (k - 2) := by
    have h : ((wordFactorComplexity thueMorseQuarto (2 ^ k) + 2 : ℕ) : ℤ) =
        ((13 * 2 ^ (k - 2) : ℕ) : ℤ) := by
      push_cast
      linarith
    exact_mod_cast h
  have ht := (dyadic_values (wordFactorComplexity thueMorse) 48 thue_recurrence
    (by rw [thue_sixteen]) thue_seventeen k hk).1
  have htscale := dyadic_scale k 12 hk
  norm_num only [Nat.reduceMul] at htscale
  rw [htscale] at ht
  have hadd := thueMorseQuarto_complexity_eq (2 ^ k)
  omega
end
end MetaMathlibExt
