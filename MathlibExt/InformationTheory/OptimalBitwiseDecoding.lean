/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.InformationTheory.Hamming
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

namespace InformationTheory

/-- **Bitwise versus codeword decoding.** Let $E$ encode a finite nonempty message set by binary
words of length $n>0$. For a nonnegative integer $d$, suppose the encodings of distinct messages are
at Hamming distance at least $d$. Give the message $I$ and finite-valued observation $Y$ any joint
law. Among functions of $Y$, let $b$ minimize the expected fraction $p_b$ of bits in error relative
to $E(I)$, with any binary word of length $n$ allowed as output, and let $g$ minimize the message
error probability $p_B=\Pr[g(Y)\ne I]$. Then $d p_B/(2n)\le p_b\le p_B$.

Source: D. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge
University Press (2003), online Version 7.2 of March 28, 2005, §13.13, Theorem 13.1, p. 221,
equation (13.39), for binary linear codes and equiprobable codewords. The finite-code, arbitrary-prior version is proved here.
<https://www.inference.org.uk/itprnn/book.pdf> -/
public theorem optimal_bitwise_vs_block {M Y : Type*} [Fintype M] [Nonempty M] [Fintype Y]
    [DecidableEq M] {n d : ℕ} (hn : 0 < n) (E : M → Fin n → Bool)
    (hd : ∀ i j, i ≠ j → d ≤ hammingDist (E i) (E j)) (p : PMF (M × Y))
    (b : Y → Fin n → Bool) (g : Y → M) :
    let B := fun v : Y → Fin n → Bool => ∑ t : M × Y, (p t).toReal * hammingDist (E t.1) (v t.2)
    let P := fun v : Y → M => ∑ t : M × Y, if v t.2 = t.1 then 0 else (p t).toReal
    (∀ v, B b ≤ B v) → (∀ v, P g ≤ P v) →
      (d : ℝ) * P g / (2 * n) ≤ B b / n ∧ B b / n ≤ P g := by
  classical
  dsimp only
  intro hb hg
  have hnear (y : Y) := Finset.exists_min_image (Finset.univ : Finset M)
    (fun i => hammingDist (E i) (b y)) Finset.univ_nonempty
  choose v _ hv using hnear
  have hp := hg v
  have hsum : (d : ℝ) * (∑ t : M × Y, if v t.2 = t.1 then 0 else (p t).toReal) ≤
      2 * ∑ t : M × Y, (p t).toReal * hammingDist (E t.1) (b t.2) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ => ?_
    split_ifs with he
    · rw [mul_zero]
      positivity
    · have hdist := (hd _ _ (Ne.symm he)).trans (hammingDist_triangle (E t.1) (b t.2) (E (v t.2)))
      rw [hammingDist_comm (b t.2)] at hdist
      have hh := hv t.2 t.1 (Finset.mem_univ _)
      have hnat : d ≤ 2 * hammingDist (E t.1) (b t.2) := by omega
      have hr : (d : ℝ) ≤ 2 * hammingDist (E t.1) (b t.2) := by exact_mod_cast hnat
      nlinarith [mul_le_mul_of_nonneg_right hr (ENNReal.toReal_nonneg (a := p t))]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · rw [← div_div, div_le_div_iff_of_pos_right hn', div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    exact (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg d)).trans (by linarith only [hsum])
  · apply (div_le_iff₀ hn').mpr
    refine (hb (fun y => E (g y))).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun t _ => ?_
    split_ifs with he
    · simp [he]
    · apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
      exact_mod_cast (hammingDist_le_card_fintype (x := E t.1) (y := E (g t.2))).trans_eq
        (Fintype.card_fin n)

end InformationTheory
