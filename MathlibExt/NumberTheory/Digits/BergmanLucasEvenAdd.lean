/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.InfiniteSum.Real
public import MathlibExt.NumberTheory.Digits.BasePhiRepresentations
import MathlibExt.NumberTheory.Digits.BasePhiConjugate
import MathlibExt.NumberTheory.Digits.BasePhiLucasPowers
public import MathlibExt.NumberTheory.LucasSequence

/-!
# Bergman expansion of $L_{2n} + k$

The Bergman expansion of $L_{2n} + k$ is obtained from the Bergman expansion of $k$ by
adjoining the positions $2n$ and $-2n$ whenever $k \le L_{2n-1}$; the proof bounds the
lowest position of a Bergman expansion through its conjugate golden ratio sum and uses
uniqueness of Bergman expansions. Here $n \ge 1$ and $k$ is a natural number.

For $n \ge 1$, the three Bergman expansions of $L_{2n}-1$, $L_{2n}$ and $L_{2n}+1$ have
identical negative parts. The proof constructs the three supports and uses uniqueness:
the sum of the odd positive powers below $2n$ telescopes to $\varphi^{2n}-1$.

## References

* F. Michel Dekking, *The Structure of Base Phi Expansions*, INTEGERS 24 (2024),
  Article A24, pp. 1–28, Lemma 8 (Trident Splitting), p. 19, and equations (2)–(3), p. 5.
  https://math.colgate.edu/~integers/y24/y24.pdf
* F. Michel Dekking, *How to Add Two Natural Numbers in Base Phi*, The Fibonacci Quarterly
  59 (2021), no. 1, pp. 19–22. Page 22 gives the support of $L_{2n}-1$.
  https://www.mathstat.dal.ca/FQ/Papers/59-1/dekking04182020.pdf
* Michel Dekking and Ad van Loon, *Counting Base Phi Representations*, The Fibonacci Quarterly
  62 (2024), no. 2, pp. 112–124, Theorem 5.2 I, p. 122, citing the preceding paper.
  https://www.mathstat.dal.ca/FQ/Papers/62-2/dekking11102023.pdf
* The proof reuses `BasePhiLucasPowers.pair_value` from `BasePhiLucasPowers` and
  `BasePhiRepresentations.pow_add_prev` from `BasePhiRepresentations`.
-/

open scoped goldenRatio

namespace MetaMathlibExt

namespace bergman_lucas_even_add

open BasePhiConjugate
open BasePhiRepresentations (value_pow_le_of_mem)

private theorem upper_bound {S : Finset ℤ} {n k : ℕ} (hn : 1 ≤ n)
    (hk : k ≤ lucasNumber (2 * n - 1)) (hSk : basePhiValue S = k) :
    ∀ i ∈ S, i ≤ 2 * (n : ℤ) - 2 := by
  intro i hi
  by_contra hlt
  have hlt : 2 * (n : ℤ) - 2 < i := not_le.mp hlt
  have hexp : ((2 * n - 1 : ℕ) : ℤ) ≤ i := by
    have hcast : ((2 * n - 1 : ℕ) : ℤ) = 2 * (n : ℤ) - 1 := by
      rw [show 2 * n - 1 = 2 * (n - 1) + 1 by omega, Nat.cast_add, Nat.cast_mul,
        Nat.cast_sub hn]
      push_cast
      ring
    rw [hcast]
    omega
  have hle : φ ^ ((2 * n - 1 : ℕ) : ℤ) ≤ φ ^ i :=
    zpow_le_zpow_right₀ Real.one_lt_goldenRatio.le hexp
  have h1 : φ ^ i ≤ (k : ℝ) := by
    rw [← hSk]
    exact value_pow_le_of_mem hi
  have h2 : (k : ℝ) ≤ (lucasNumber (2 * n - 1) : ℝ) := by exact_mod_cast hk
  have h3 := BasePhiLucasPowers.lucas_odd_lt (n - 1)
  rw [show 2 * (n - 1) + 1 = 2 * n - 1 by omega] at h3
  linarith

private theorem min_ge {S : Finset ℤ} {n k : ℕ} (hn : 1 ≤ n)
    (hk : k ≤ lucasNumber (2 * n - 1)) (hS : IsBergmanExpansion S)
    (hSk : basePhiValue S = k) (hne : S.Nonempty) :
    -(2 * (n : ℤ)) + 2 ≤ S.min' hne := by
  set m := S.min' hne
  have hm : m ∈ S := Finset.min'_mem S hne
  have hmin : ∀ i ∈ S, m ≤ i := fun i hi => Finset.min'_le S i hi
  have hC := conj_factor_gt hS hm hmin
  have hCpos : (0 : ℝ) < ∑ i ∈ S, ψ ^ (i - m) := by
    have hψpos : (0 : ℝ) < -ψ := by linarith [Real.goldenConj_neg]
    linarith
  have hfactor : ∑ i ∈ S, ψ ^ i = ψ ^ m * ∑ i ∈ S, ψ ^ (i - m) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← zpow_add₀ Real.goldenConj_ne_zero]
    congr 1
    omega
  have hconj := conj_sum_eq hSk
  have hkge : (0 : ℝ) ≤ (k : ℝ) := by positivity
  have hnotOdd : ¬ Odd m := by
    intro hodd
    have hneg : ψ ^ m < 0 := by
      obtain ⟨t, ht⟩ := hodd
      rw [ht, zpow_add₀ Real.goldenConj_ne_zero, zpow_mul, zpow_one]
      have hsq : (0 : ℝ) < ψ ^ (2 : ℤ) := by
        rw [zpow_ofNat, pow_two]
        exact mul_pos_of_neg_of_neg Real.goldenConj_neg Real.goldenConj_neg
      have hpow : (0 : ℝ) < (ψ ^ (2 : ℤ)) ^ t := zpow_pos hsq _
      exact mul_neg_of_pos_of_neg hpow Real.goldenConj_neg
    have hlt : ψ ^ m * ∑ i ∈ S, ψ ^ (i - m) < 0 :=
      mul_neg_of_neg_of_pos hneg hCpos
    rw [← hfactor, hconj] at hlt
    linarith
  have heven : Even m := by
    rcases Int.even_or_odd m with h | h
    · exact h
    · exact absurd h hnotOdd
  by_contra hlt
  have hlt : m < -(2 * (n : ℤ)) + 2 := not_le.mp hlt
  have hmle : m ≤ -(2 * (n : ℤ)) := by
    obtain ⟨t, ht⟩ := heven
    omega
  have hC' : φ⁻¹ < ∑ i ∈ S, ψ ^ (i - m) := by
    rw [Real.inv_goldenRatio]
    exact hC
  have hprod : φ⁻¹ * φ ^ (-m) < (k : ℝ) := by
    have hpos : (0 : ℝ) < φ ^ (-m) := zpow_pos Real.goldenRatio_pos _
    have h1 : φ⁻¹ * φ ^ (-m) < (∑ i ∈ S, ψ ^ (i - m)) * φ ^ (-m) :=
      mul_lt_mul_of_pos_right hC' hpos
    have h2 : (∑ i ∈ S, ψ ^ (i - m)) * φ ^ (-m) = (k : ℝ) := by
      rw [mul_comm, ← even_pow_eq heven, ← hfactor, hconj]
    linarith
  have hpow : φ ^ ((2 : ℤ) * (n : ℤ) - 1) ≤ φ⁻¹ * φ ^ (-m) := by
    have hexp : (2 : ℤ) * (n : ℤ) - 1 ≤ -m + -1 := by omega
    have h3 : φ ^ ((2 : ℤ) * (n : ℤ) - 1) ≤ φ ^ (-m + -1) :=
      zpow_le_zpow_right₀ Real.one_lt_goldenRatio.le hexp
    have h4 : φ ^ (-m + -1) = φ⁻¹ * φ ^ (-m) := by
      rw [zpow_add₀ Real.goldenRatio_ne_zero, zpow_neg_one, mul_comm]
    linarith
  have h2 : (k : ℝ) ≤ (lucasNumber (2 * n - 1) : ℝ) := by exact_mod_cast hk
  have h3 := BasePhiLucasPowers.lucas_odd_lt (n - 1)
  rw [show 2 * (n - 1) + 1 = 2 * n - 1 by omega] at h3
  have hexp2 : ((2 * n - 1 : ℕ) : ℤ) = (2 : ℤ) * (n : ℤ) - 1 := by
    rw [show 2 * n - 1 = 2 * (n - 1) + 1 by omega, Nat.cast_add, Nat.cast_mul,
      Nat.cast_sub hn]
    push_cast
    ring
  rw [hexp2] at h3
  linarith

private theorem lower_bound {S : Finset ℤ} {n k : ℕ} (hn : 1 ≤ n)
    (hk : k ≤ lucasNumber (2 * n - 1)) (hS : IsBergmanExpansion S)
    (hSk : basePhiValue S = k) :
    ∀ i ∈ S, -(2 * (n : ℤ)) + 2 ≤ i := by
  intro i hi
  by_cases hne : S.Nonempty
  · have hmin := min_ge hn hk hS hSk hne
    have hle := Finset.min'_le S i hi
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne] at hi
    simp at hi

end bergman_lucas_even_add

/-- **Bergman expansion of $L_{2n} + k$.** Let $n \ge 1$ and let $k$ be a natural number with
$k \le L_{2n-1}$, where $L_m$ is the $m$-th Lucas number. Let $S$ and $T$ be finite sets of
integers, each with no two consecutive elements (Bergman expansions), whose base phi values are
$k$ and $L_{2n} + k$ respectively. Then $2n \notin S$, $-2n \notin S$, and
$T = S \cup \{2n, -2n\}$.

Source: Michel Dekking and Ad van Loon, *Counting Base Phi Representations*,
Fibonacci Quarterly 62 (2024), Article 62-2/dekking11102023, Theorem 5.2 I,
quoting F. M. Dekking, *How to add two numbers in base phi*
(`fq-2024-dekking11102023-thm-5.2`). -/
public theorem bergman_lucas_even_add (n k : ℕ) (hn : 1 ≤ n)
    (hk : k ≤ lucasNumber (2 * n - 1)) {S T : Finset ℤ}
    (hS : IsBergmanExpansion S) (hSk : basePhiValue S = k)
    (hT : IsBergmanExpansion T) (hTN : basePhiValue T = (lucasNumber (2 * n) + k : ℕ)) :
    (2 * n : ℤ) ∉ S ∧ -(2 * n : ℤ) ∉ S ∧ T = insert (2 * n : ℤ) (insert (-(2 * n : ℤ)) S) := by
  have hnZ : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  have hub := bergman_lucas_even_add.upper_bound hn hk hSk
  have hlb := bergman_lucas_even_add.lower_bound hn hk hS hSk
  have hnotA : (2 : ℤ) * (n : ℤ) ∉ S := by
    intro h
    have := hub _ h
    omega
  have hnotB : -(2 * (n : ℤ)) ∉ S := by
    intro h
    have := hlb _ h
    omega
  refine ⟨hnotA, hnotB, ?_⟩
  have hval : basePhiValue (insert (2 * (n : ℤ)) (insert (-(2 * (n : ℤ))) S)) =
      basePhiValue T := by
    have hnotA' : (2 : ℤ) * (n : ℤ) ∉ insert (-(2 * (n : ℤ))) S := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨by omega, hnotA⟩
    rw [basePhiValue_eq_sum, Finset.sum_insert hnotA', Finset.sum_insert hnotB,
      ← basePhiValue_eq_sum S, hSk, ← add_assoc, BasePhiLucasPowers.pair_value, hTN]
    norm_cast
  have hberg : IsBergmanExpansion
      (insert (2 * (n : ℤ)) (insert (-(2 * (n : ℤ))) S)) := by
    intro i hi
    have hi' : i = 2 * (n : ℤ) ∨ i = -(2 * (n : ℤ)) ∨ i ∈ S := by
      simpa [Finset.mem_insert] using hi
    simp only [Finset.mem_insert, not_or]
    refine ⟨?_, ?_, ?_⟩
    · rcases hi' with rfl | rfl | hiS
      · omega
      · omega
      · intro heq
        have := hub i hiS
        omega
    · rcases hi' with rfl | rfl | hiS
      · omega
      · omega
      · intro heq
        have := hlb i hiS
        omega
    · rcases hi' with rfl | rfl | hiS
      · intro hmem
        have := hub _ hmem
        omega
      · intro hmem
        have := hlb _ hmem
        omega
      · exact hS i hiS
  have heq := BasePhiRepresentations.bergman_eq_of_value_eq hberg hT hval
  exact heq.symm


private theorem sum_odd_goldenRatio_powers (n : ℕ) :
    ∑ i ∈ Finset.range n, φ ^ (2 * (i : ℤ) + 1) = φ ^ (2 * (n : ℤ)) - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h := BasePhiRepresentations.pow_add_prev (2 * (n : ℤ) + 1)
    rw [show 2 * (n : ℤ) + 1 - 1 = 2 * (n : ℤ) by omega,
      show 2 * (n : ℤ) + 1 + 1 = 2 * ((n + 1 : ℕ) : ℤ) by push_cast; omega] at h
    linarith

/-- **Trident splitting at an even Lucas number.** Let $n \ge 1$ and let $L_{2n}$ be the $2n$-th
Lucas number. If $S_1$, $S_2$ and $S_3$ are base phi expansions of $L_{2n} - 1$, $L_{2n}$ and
$L_{2n} + 1$ respectively, each given as the set of positions of its digits $1$, then the
negative positions $i < 0$ of $S_1$, of $S_2$ and of $S_3$ are the same.

In the paper's terms, the last number $L_{2n} - 1$ of the Lucas interval $\Lambda_{2n-1}$ and the
first two numbers $L_{2n}$, $L_{2n} + 1$ of $\Lambda_{2n}$ form a trident: three consecutive
numbers $N$, $N + 1$, $N + 2$ with $\beta^-(N) = \beta^-(N+1) = \beta^-(N+2)$, where $\beta^-$ is
the negative part of the base phi expansion.

Source: F. Michel Dekking, *The Structure of Base Phi Expansions*, INTEGERS 24
(2024), Article A24, Lemma 8 (`integers-2024-A24-lem-8`). -/
public theorem basePhi_trident_splitting (n : ℕ) (hn : 1 ≤ n) (S₁ S₂ S₃ : Finset ℤ)
    (h₁ : IsBasePhiExpansion (lucasNumber (2 * n) - 1) S₁)
    (h₂ : IsBasePhiExpansion (lucasNumber (2 * n)) S₂)
    (h₃ : IsBasePhiExpansion (lucasNumber (2 * n) + 1) S₃) :
    S₁.filter (· < 0) = S₂.filter (· < 0) ∧ S₂.filter (· < 0) = S₃.filter (· < 0) := by
  let a : ℤ := 2 * (n : ℤ)
  let O : Finset ℤ := (Finset.range n).image fun i : ℕ => 2 * (i : ℤ) + 1
  have ha : 2 ≤ a := by dsimp [a]; omega
  have hnot : -a ∉ O := by
    simp only [O, Finset.mem_image, Finset.mem_range]
    rintro ⟨i, _, hi⟩
    omega
  have hsum : ∑ i ∈ O, φ ^ i = φ ^ a - 1 := by
    have hinj : Function.Injective (fun i : ℕ => 2 * (i : ℤ) + 1) := by
      intro i j h
      change 2 * (i : ℤ) + 1 = 2 * (j : ℤ) + 1 at h
      omega
    dsimp only [O]
    rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]
    exact sum_odd_goldenRatio_powers n
  have hpair : φ ^ a + φ ^ (-a) = (lucasNumber (2 * n) : ℝ) :=
    BasePhiLucasPowers.pair_value n
  have hpos : 1 ≤ lucasNumber (2 * n) := by
    have h : (0 : ℝ) < lucasNumber (2 * n) := by
      rw [← hpair]
      exact add_pos (zpow_pos Real.goldenRatio_pos _) (zpow_pos Real.goldenRatio_pos _)
    exact Nat.succ_le_of_lt (by exact_mod_cast h)
  have hs₁ : S₁ = insert (-a) O := by
    refine (IsBasePhiExpansion.iff_eq_of_bergman_value ?_ ?_).mp h₁
    · apply isBergmanExpansion_iff.mpr
      intro i hi hj
      simp only [Finset.mem_insert, O, Finset.mem_image, Finset.mem_range] at hi hj
      rcases hi with hi | ⟨p, _, hp⟩ <;> rcases hj with hj | ⟨q, _, hq⟩ <;> omega
    · rw [Nat.cast_sub hpos, Nat.cast_one, basePhiValue_eq_sum, Finset.sum_insert hnot, hsum]
      linarith
  have hs₂ : S₂ = {a, -a} := by
    refine (IsBasePhiExpansion.iff_eq_of_bergman_value ?_ ?_).mp h₂
    · apply isBergmanExpansion_iff.mpr
      intro i hi hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
      omega
    · rw [basePhiValue_eq_sum, Finset.sum_insert (by simp; omega), Finset.sum_singleton, hpair]
  have hs₃ : S₃ = {a, 0, -a} := by
    refine (IsBasePhiExpansion.iff_eq_of_bergman_value ?_ ?_).mp h₃
    · apply isBergmanExpansion_iff.mpr
      intro i hi hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
      omega
    · rw [basePhiValue_eq_sum, Finset.sum_insert (by simp; omega),
        Finset.sum_insert (by simp; omega), Finset.sum_singleton, zpow_zero, Nat.cast_add,
        Nat.cast_one]
      linarith
  have hneg : (insert (-a) O).filter (· < 0) = {-a} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, O,
      Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨hi | ⟨j, _, hj⟩, hlt⟩
      · exact hi
      · omega
    · rintro rfl
      exact ⟨Or.inl rfl, by omega⟩
  have hsingle : ({-a} : Finset ℤ).filter (· < 0) = {-a} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨And.left, fun h => ⟨h, by omega⟩⟩
  rw [hs₁, hs₂, hs₃, hneg]
  simp [Finset.filter_insert, show ¬ a < 0 by omega, hsingle]

end MetaMathlibExt
