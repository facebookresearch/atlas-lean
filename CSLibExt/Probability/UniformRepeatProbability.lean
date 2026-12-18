/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.IIDRepeatProbability
public import CSLibExt.Crypto.Hash.Birthday
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The uniform law minimizes the repeat probability

For `k` i.i.d. samples from any probability mass function on a nonempty finite
type of size `n`, the probability of pairwise distinct samples is at most
`n.descFactorial k / n ^ k`, attained by the uniform law, which hence minimizes
the collision probability `Cslib.Crypto.Birthday.collisionProb`.

Main result: `PMF.iidRepeatProbability_uniform_minimizes_holds`. The upper bound
and the uniform exact value are `PMF.iidRepeatProbability_uniform_minimizes`;
the collision inequality follows by identifying
`Cslib.Crypto.Birthday.collisionProb` with the uniform repeat probability
through `Cslib.Crypto.Birthday.collisionProb_eq`.

`PMF.iidRepeatProbability_birthday_bounds` gives the birthday bounds for every
law: the repeat probability of `k` samples is at least
`1 - exp (-k (k - 1) / (2 n))`, which is at least `min (k (k - 1) / (4 n)) 0.63`,
and for the uniform law and `2 k < n` it is at most `1 - exp (-k (k - 1) / n)`;
the source below states these bounds as Theorem B.1 and Corollary B.2, the bounds
for an arbitrary law for `k ≥ 2`.

Source: Dan Boneh and Victor Shoup, *A Graduate Course in Applied Cryptography*,
version 0.6, 2023, §B.1, proof of Corollary B.2.
-/

public section

open scoped ENNReal

namespace PMF

/-- For any probability mass function `p` on a nonempty finite type `α` of cardinality `n`,
the probability that `k` independent samples from `p` are pairwise distinct is at most
`n.descFactorial k / n^k`. The uniform law `uniformFintype α` attains this bound and minimizes
the probability of a collision, expressed by `Cslib.Crypto.Birthday.collisionProb`; its exact
value is given by `Cslib.Crypto.Birthday.collisionProb_eq`.

Nonemptiness ensures that the uniform law is defined. The sample count `k` is arbitrary,
including zero and values greater than `n`.

Source: Dan Boneh and Victor Shoup, *A Graduate Course in Applied Cryptography*,
version 0.6, 2023, §B.1, proof of Corollary B.2. -/
public theorem iidRepeatProbability_uniform_minimizes_holds
    (α : Type*) [Fintype α] [Nonempty α] (p : PMF α) (k : ℕ) :
    p.iidDistinctProbability k ≤
        ((Fintype.card α).descFactorial k : ℝ≥0∞) / (Fintype.card α : ℝ≥0∞) ^ k ∧
      (uniformFintype α).iidDistinctProbability k =
        ((Fintype.card α).descFactorial k : ℝ≥0∞) / (Fintype.card α : ℝ≥0∞) ^ k ∧
      Cslib.Crypto.Birthday.collisionProb α k ≤ (p.iidRepeatProbability k).toReal
    := by
  obtain ⟨hle, hcount, hrep⟩ := iidRepeatProbability_uniform_minimizes α p k
  have hU := (uniformFintype α).iidDistinctProbability_add_iidRepeatProbability k
  have hx_le : ((Fintype.card α).descFactorial k : ℝ≥0∞) /
      (Fintype.card α : ℝ≥0∞) ^ k ≤ 1 := by
    rw [← hcount]
    calc (uniformFintype α).iidDistinctProbability k
        ≤ (uniformFintype α).iidDistinctProbability k +
          (uniformFintype α).iidRepeatProbability k := le_self_add
      _ = 1 := hU
  have hx_ne : ((Fintype.card α).descFactorial k : ℝ≥0∞) /
      (Fintype.card α : ℝ≥0∞) ^ k ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top hx_le
  have hrepU : (uniformFintype α).iidRepeatProbability k =
      1 - ((Fintype.card α).descFactorial k : ℝ≥0∞) /
        (Fintype.card α : ℝ≥0∞) ^ k := by
    rw [(uniformFintype α).iidRepeatProbability_eq_one_sub k, hcount]
  have hmain : Cslib.Crypto.Birthday.collisionProb α k =
      ((uniformFintype α).iidRepeatProbability k).toReal := by
    rw [Cslib.Crypto.Birthday.collisionProb_eq α k, hrepU,
      ENNReal.toReal_sub_of_le hx_le ENNReal.one_ne_top, ENNReal.toReal_one,
      ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow,
      ENNReal.toReal_natCast]
  have hP := p.iidDistinctProbability_add_iidRepeatProbability k
  have hfinP : p.iidRepeatProbability k ≠ ⊤ := by
    have hle : p.iidRepeatProbability k ≤
        p.iidDistinctProbability k + p.iidRepeatProbability k := by
      rw [add_comm (p.iidDistinctProbability k)]
      exact le_self_add
    exact ne_top_of_le_ne_top ENNReal.one_ne_top (hle.trans_eq hP)
  refine ⟨hle, hcount, ?_⟩
  rw [hmain]
  exact ENNReal.toReal_mono hfinP hrep

/-- For `0 ≤ x ≤ 1`, `exp (-x) ≤ 1 - x / 2`, since
`exp x * (1 - x / 2) ≥ (1 + x) (1 - x / 2) ≥ 1`. -/
private theorem exp_neg_le_one_sub_half {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    Real.exp (-x) ≤ 1 - x / 2 := by
  have hadd := Real.add_one_le_exp x
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀' (Real.exp_pos x)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hadd) (by linarith : (0 : ℝ) ≤ 1 - x / 2),
    mul_nonneg hx₀ (sub_nonneg.mpr hx₁)]

/-- For `0 ≤ x`, `min (x / 2) 0.63 ≤ 1 - exp (-x)`: for `x ≤ 1` from `exp (-x) ≤ 1 - x / 2`,
and for `1 ≤ x` from `exp (-x) ≤ exp (-1) < 0.37`. -/
private theorem min_half_le_one_sub_exp_neg {x : ℝ} (hx : 0 ≤ x) :
    min (x / 2) 0.63 ≤ 1 - Real.exp (-x) := by
  rcases le_total x 1 with h1 | h1
  · have := exp_neg_le_one_sub_half hx h1
    exact (min_le_left _ _).trans (by linarith)
  · have hle : Real.exp (-x) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    have hd9 : Real.exp (-1) < 37 / 100 := Real.exp_neg_one_lt_d9.trans (by norm_num)
    have h63 : (0.63 : ℝ) = 63 / 100 := by norm_num
    exact (min_le_right _ _).trans (by rw [h63]; linarith)

/-- For `0 < n` and `2 k ≤ n + 2`, `exp (-k (k - 1) / n) ≤ n (n - 1) ⋯ (n - k + 1) / n ^ k`,
by induction on `k`, multiplying by `1 - j / n ≥ exp (-2 j / n)` for each `j < k`. -/
private theorem exp_neg_le_descFactorial_div_pow {n : ℕ} (hn : 0 < n) :
    ∀ k : ℕ, 2 * k ≤ n + 2 →
      Real.exp (-((k : ℝ) * ((k : ℝ) - 1) / n)) ≤ (n.descFactorial k : ℝ) / (n : ℝ) ^ k
  | 0, _ => by simp
  | k + 1, hk => by
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hkn : k ≤ n := by omega
    have ih := exp_neg_le_descFactorial_div_pow hn k (by omega)
    have h2k : 2 * (k : ℝ) / n ≤ 1 := by
      rw [div_le_one hnR]
      exact_mod_cast (by omega : 2 * k ≤ n)
    have ht : Real.exp (-(2 * (k : ℝ) / n)) ≤ 1 - (k : ℝ) / n := by
      have h := exp_neg_le_one_sub_half (by positivity) h2k
      have heq : 2 * (k : ℝ) / n / 2 = (k : ℝ) / n := by ring
      linarith
    have hsplit : -(((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) / n) =
        -((k : ℝ) * ((k : ℝ) - 1) / n) + -(2 * (k : ℝ) / n) := by
      push_cast
      ring
    have hD : ((n.descFactorial (k + 1) : ℕ) : ℝ) / (n : ℝ) ^ (k + 1) =
        (n.descFactorial k : ℝ) / (n : ℝ) ^ k * (1 - (k : ℝ) / n) := by
      have hn0 : (n : ℝ) ≠ 0 := hnR.ne'
      rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hkn, pow_succ]
      field_simp
    rw [hsplit, Real.exp_add, hD]
    exact mul_le_mul ih ht (Real.exp_pos _).le (by positivity)

/-- **Birthday bounds for i.i.d. samples from any law.** Let $\alpha$ be a nonempty finite set
with $n$ elements, $p$ a probability distribution on $\alpha$ and $k$ a natural number. Write
$P_p(k)$ for the probability that $k$ independent samples $x_1, \dots, x_k$ from $p$ satisfy
$x_i = x_j$ for some $i < j$. Then

$$
P_p(k) \ge 1 - e^{-k(k-1)/(2n)} \ge \min\Bigl(\frac{k(k-1)}{4n},\ 0.63\Bigr),
$$

and if $2k < n$, that is, $k < n/2$, the uniform distribution $u$ on $\alpha$, which gives mass
$1/n$ to every element, satisfies $P_u(k) \le 1 - e^{-k(k-1)/n}$.

Source: [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography* (Appendix B,
Theorem B.1 and Corollary B.2)][boneh2023graduate], where the lower bounds for an arbitrary law
are stated for $k \ge 2$. -/
public theorem iidRepeatProbability_birthday_bounds
    (α : Type*) [Fintype α] [Nonempty α] (p : PMF α) (k : ℕ) :
    1 - Real.exp (-((k : ℝ) * ((k : ℝ) - 1) / (2 * Fintype.card α))) ≤
        (p.iidRepeatProbability k).toReal ∧
      min ((k : ℝ) * ((k : ℝ) - 1) / (4 * Fintype.card α)) 0.63 ≤
        1 - Real.exp (-((k : ℝ) * ((k : ℝ) - 1) / (2 * Fintype.card α))) ∧
      (2 * k < Fintype.card α →
        ((uniformFintype α).iidRepeatProbability k).toReal ≤
          1 - Real.exp (-((k : ℝ) * ((k : ℝ) - 1) / Fintype.card α))) := by
  refine ⟨(Cslib.Crypto.Birthday.one_sub_exp_le_collisionProb α k).trans
    (iidRepeatProbability_uniform_minimizes_holds α p k).2.2, ?_, fun hk => ?_⟩
  · have hkk : (0 : ℝ) ≤ (k : ℝ) * ((k : ℝ) - 1) := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · exact mul_nonneg (Nat.cast_nonneg k) (sub_nonneg.mpr (by exact_mod_cast hk))
    have h4 : (k : ℝ) * ((k : ℝ) - 1) / (4 * Fintype.card α) =
        (k : ℝ) * ((k : ℝ) - 1) / (2 * Fintype.card α) / 2 := by
      ring
    rw [h4]
    exact min_half_le_one_sub_exp_neg (div_nonneg hkk (by positivity))
  · have hle : ((Fintype.card α).descFactorial k : ℝ≥0∞) / (Fintype.card α : ℝ≥0∞) ^ k ≤ 1 := by
      rw [← iidDistinctProbability_uniformFintype α k]
      exact le_self_add.trans_eq
        ((uniformFintype α).iidDistinctProbability_add_iidRepeatProbability k)
    rw [iidRepeatProbability_eq_one_sub, iidDistinctProbability_uniformFintype,
      ENNReal.toReal_sub_of_le hle ENNReal.one_ne_top, ENNReal.toReal_one, ENNReal.toReal_div,
      ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_natCast, sub_le_sub_iff_left]
    exact exp_neg_le_descFactorial_div_pow Fintype.card_pos k (by omega)

end PMF
