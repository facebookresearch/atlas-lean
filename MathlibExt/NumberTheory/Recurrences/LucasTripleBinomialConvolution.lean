/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import MathlibExt.NumberTheory.LucasSequence
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.DixonSummation
import MathlibExt.NumberTheory.Recurrences.LucasAlternatingSquaredBinomialSum
import MathlibExt.NumberTheory.Recurrences.LucasSequenceAddition

/-!
# Lucas convolution with triple binomial weights

Choosing the same nested subsets in two ways reduces the triple weight to a central binomial
coefficient times a squared binomial coefficient. Reflecting the index then gives the
squared-binomial Lucas convolution, which uses the Lucas addition formula and
Vandermonde's identity. The alternating triple weight instead reduces by the same reflection
and addition argument to the asymmetric Dixon sum with parameters $(n,n,3n)$.

## References

* John M. Campbell and Emrah Kılıç, *Binomial Sums Involving Second-Order Linearly Recurrent
  Sequences*, The Fibonacci Quarterly 62 (2024), no. 1, 57–64, Propositions 2.3, 2.8 (p. 62),
  and 2.10. https://www.mathstat.dal.ca/FQ/Papers/62-1/campbell10202023.pdf#page=6
* Abdelmalek Abdesselam, *An algebraic independence result related to a conjecture of Dixmier on
  binary form invariants*, Research in the Mathematical Sciences 6 (2019), Article 26,
  Section 3, Proposition 5 (Dixon's summation). We use its factorial-normalized form
  `dixon_summation_invFact` from `MathlibExt.Combinatorics.DixonSummation`.
* The reflection argument for the alternating weight follows
  `lucasU_lucasV_sum_choose_cube_alternating` in
  `MathlibExt.NumberTheory.Recurrences.LucasDixonBinomialSum`.
* Vladimir V. Kruchinin and Maria Y. Perminova, *Identities and Hadamard Product of the Generalized
  Fibonacci, Lucas, Catalan, and Harmonic Numbers*, Journal of Integer Sequences 28 (2025),
  Article 25.8.8, 1–17, Proposition 1 (Lucas addition formula) and Theorem 2 (symmetric weights).
-/

namespace MetaMathlibExt

open Finset

set_option backward.proofsInPublic true in
/-- **Sum of $\binom{n}{k} \binom{2n}{n+k} \binom{n+k}{k}$ with Lucas sequences.** Let $p$ be an
integer and let $U_n$ and $V_n$ be the Lucas sequences $U(p, -1)$ and $V(p, -1)$, so $U_0 = 0$,
$U_1 = 1$, $V_0 = 2$, $V_1 = p$ and both satisfy $X_{j+2} = p X_{j+1} + X_j$. Then for every
natural number $n$,
$$\sum_{k=0}^{n} \binom{n}{k} \binom{2n}{n+k} \binom{n+k}{k} U_k V_{n-k} = \binom{2n}{n}^2 U_n.$$

Source: John M. Campbell and Emrah Kılıç, *Binomial Sums Involving Second-Order Linearly Recurrent
Sequences*, The Fibonacci Quarterly 62 (2024), Article 62-1/campbell10202023, Proposition 2.10. -/
public theorem lucasU_lucasV_sum_choose_n_plus_k (p : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k * (2 * n).choose (n + k) * (n + k).choose k : ℤ) *
          lucasU ⟨p, -1, by decide⟩ k * lucasV ⟨p, -1, by decide⟩ (n - k) =
      ((2 * n).choose n : ℤ) ^ 2 * lucasU ⟨p, -1, by decide⟩ n := by
  let P : LucasSequenceParams := ⟨p, -1, by decide⟩
  have hweight (k : ℕ) :
      (n.choose k * (2 * n).choose (n + k) * (n + k).choose k : ℤ) =
        ((2 * n).choose n : ℤ) * (n.choose k : ℤ) ^ 2 := by
    have hprod : (2 * n).choose (n + k) * (n + k).choose n = (2 * n).choose n * n.choose k := by
      simpa only [two_mul, Nat.add_sub_cancel_left] using
        (Nat.choose_mul (n := 2 * n) (Nat.le_add_right n k))
    norm_cast
    rw [← Nat.choose_symm_add (a := n) (b := k), mul_assoc, hprod, pow_two, mul_left_comm]
  have hsquared :
      ∑ k ∈ range (n + 1), (n.choose k : ℤ) ^ 2 * lucasU P k * lucasV P (n - k) =
        ((2 * n).choose n : ℤ) * lucasU P n := by
    rw [← sum_range_reflect]
    refine Eq.trans (sum_congr rfl fun k hk => ?_) (lucasU_lucasV_sum_choose_sq p n)
    have hkn := mem_range_succ_iff.mp hk
    rw [Nat.add_sub_cancel, Nat.sub_sub_self hkn, Nat.choose_symm hkn]
  change (∑ k ∈ range (n + 1),
    (n.choose k * (2 * n).choose (n + k) * (n + k).choose k : ℤ) *
      lucasU P k * lucasV P (n - k)) = ((2 * n).choose n : ℤ) ^ 2 * lucasU P n
  calc
    _ = ∑ k ∈ range (n + 1), ((2 * n).choose n : ℤ) *
          ((n.choose k : ℤ) ^ 2 * lucasU P k * lucasV P (n - k)) := by
      refine sum_congr rfl fun k _ => ?_
      rw [hweight]
      simp only [mul_assoc]
    _ = _ := by rw [← mul_sum, hsquared, pow_two, mul_assoc]

private def tripleDixonWeight (n k : ℕ) : ℤ :=
  ((2 * n).choose k * (4 * n).choose k * (4 * n).choose (2 * n + k) : ℤ) * (-1) ^ k

-- The three binomials use the six factorials of the asymmetric Dixon summand.
private theorem tripleDixonWeight_sum (n : ℕ) :
    ∑ k ∈ range (2 * n + 1), tripleDixonWeight n k =
      (-1 : ℤ) ^ n * ((2 * n).choose n * (5 * n).choose (2 * n) : ℤ) := by
  let f (j : ℤ) : ℚ := (-1 : ℚ) ^ j * invFact (n + j) * invFact (n - j) *
    invFact (n + j) * invFact (n - j) * invFact (3 * n + j) * invFact (3 * n - j)
  let M : ℚ := ((2 * n).factorial : ℚ) * ((4 * n).factorial : ℚ) ^ 2
  have hshift : (∑ k ∈ range (2 * n + 1), f ((k : ℤ) - n)) =
      ∑ j ∈ Icc (-(n : ℤ)) n, f j := by
    refine sum_bij (fun k _ => (k : ℤ) - n) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro k hk
      have hk' := mem_range_succ_iff.mp hk
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    · intro k _ l _ he
      omega
    · intro j hj
      obtain ⟨hlo, hhi⟩ := mem_Icc.mp hj
      have hnonneg : 0 ≤ j + (n : ℤ) := by omega
      have hc := Int.toNat_of_nonneg hnonneg
      exact ⟨(j + (n : ℤ)).toNat, mem_range_succ_iff.mpr (by omega), by omega⟩
  have hterm (k : ℕ) (hk : k ≤ 2 * n) :
      ((2 * n).choose k * (4 * n).choose k * (4 * n).choose (2 * n + k) : ℚ) * (-1) ^ k =
        ((-1 : ℚ) ^ n * M) * f ((k : ℤ) - n) := by
    have ha : (n : ℤ) + ((k : ℤ) - n) = k := by omega
    have hb : (n : ℤ) - ((k : ℤ) - n) = ((2 * n - k : ℕ) : ℤ) := by omega
    have hc : 3 * (n : ℤ) + ((k : ℤ) - n) = ((2 * n + k : ℕ) : ℤ) := by omega
    have hd : 3 * (n : ℤ) - ((k : ℤ) - n) = ((4 * n - k : ℕ) : ℤ) := by omega
    have hs : (-1 : ℚ) ^ n * (-1 : ℚ) ^ ((k : ℤ) - n) = (-1 : ℚ) ^ k := by
      calc
        _ = (-1 : ℚ) ^ (n : ℤ) * (-1 : ℚ) ^ ((k : ℤ) - n) := by rw [zpow_natCast]
        _ = _ := by rw [← zpow_add₀ (by norm_num), ha, zpow_natCast]
    dsimp only [M, f]
    rw [ha, hb, hc, hd]
    simp only [invFact_natCast, Nat.cast_choose ℚ hk,
      Nat.cast_choose ℚ (show k ≤ 4 * n by omega),
      Nat.cast_choose ℚ (show 2 * n + k ≤ 4 * n by omega),
      show 4 * n - (2 * n + k) = 2 * n - k by omega, div_eq_mul_inv, mul_inv_rev]
    rw [← hs]
    ring
  have h2 : (n : ℤ) + n = ((2 * n : ℕ) : ℤ) := by omega
  have h3 : 3 * (n : ℤ) = ((3 * n : ℕ) : ℤ) := by omega
  have h4 : (n : ℤ) + 3 * (n : ℤ) = ((4 * n : ℕ) : ℤ) := by omega
  have h5 : (n : ℤ) + n + 3 * (n : ℤ) = ((5 * n : ℕ) : ℤ) := by omega
  have hdixon : (∑ j ∈ Icc (-(n : ℤ)) n, f j) =
      ((5 * n).factorial : ℚ) * ((2 * n).factorial : ℚ)⁻¹ * ((4 * n).factorial : ℚ)⁻¹ *
        ((4 * n).factorial : ℚ)⁻¹ * (n.factorial : ℚ)⁻¹ * (n.factorial : ℚ)⁻¹ *
          ((3 * n).factorial : ℚ)⁻¹ := by
    have hd := dixon_summation_invFact (n : ℤ) n (3 * (n : ℤ))
    convert hd using 1
    · rw [h5, h2, h4, h3]
      simp only [extFact_natCast, invFact_natCast]
  have hnorm : M * (((5 * n).factorial : ℚ) * ((2 * n).factorial : ℚ)⁻¹ *
        ((4 * n).factorial : ℚ)⁻¹ * ((4 * n).factorial : ℚ)⁻¹ * (n.factorial : ℚ)⁻¹ *
          (n.factorial : ℚ)⁻¹ * ((3 * n).factorial : ℚ)⁻¹) =
      ((2 * n).choose n * (5 * n).choose (2 * n) : ℚ) := by
    dsimp only [M]
    rw [Nat.cast_choose ℚ (show n ≤ 2 * n by omega),
      Nat.cast_choose ℚ (show 2 * n ≤ 5 * n by omega),
      show 2 * n - n = n by omega, show 5 * n - 2 * n = 3 * n by omega]
    have hf (j : ℕ) : (j.factorial : ℚ) ≠ 0 := by positivity
    field_simp [hf]
  have hq : (∑ k ∈ range (2 * n + 1),
      ((2 * n).choose k * (4 * n).choose k * (4 * n).choose (2 * n + k) : ℚ) * (-1) ^ k) =
        (-1 : ℚ) ^ n * ((2 * n).choose n * (5 * n).choose (2 * n) : ℚ) := by
    calc
      _ = ∑ k ∈ range (2 * n + 1), ((-1 : ℚ) ^ n * M) * f ((k : ℤ) - n) :=
        sum_congr rfl fun k hk => hterm k (mem_range_succ_iff.mp hk)
      _ = _ := by rw [← mul_sum, hshift, hdixon, mul_assoc, hnorm]
  unfold tripleDixonWeight
  exact_mod_cast hq

open MathlibExt.NumberTheory.Recurrences.KruchininPerminovaHadamardWanted (two_mul_lucasU_add) in
set_option backward.proofsInPublic true in
/-- **Alternating triple-binomial convolution of U and V.** Let $p$ be an integer and let $U$ and
$V$ be the Lucas sequences $U(p, -1)$ and $V(p, -1)$, so that $U_0 = 0$, $U_1 = 1$, $V_0 = 2$,
$V_1 = p$, and both satisfy $X_{j+2} = p X_{j+1} + X_j$. Then for every natural number $n$
$$\sum_{k=0}^{2n} (-1)^k \binom{2n}{k} \binom{4n}{k} \binom{4n}{2n+k} U_k V_{2n-k} =
(-1)^n \binom{2n}{n} \binom{5n}{2n} U_{2n}.$$

Source: John M. Campbell and Emrah Kılıç, *Binomial Sums Involving Second-Order Linearly Recurrent
Sequences*, The Fibonacci Quarterly 62 (2024), Article 62-1/campbell10202023, Proposition 2.8. -/
public theorem lucasU_lucasV_sum_choose_triple_alternating (p : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (2 * n + 1),
        ((2 * n).choose k * (4 * n).choose k * (4 * n).choose (2 * n + k) : ℤ) * (-1) ^ k *
          lucasU ⟨p, -1, by decide⟩ k * lucasV ⟨p, -1, by decide⟩ (2 * n - k) =
      (-1) ^ n * ((2 * n).choose n * (5 * n).choose (2 * n) : ℤ) *
        lucasU ⟨p, -1, by decide⟩ (2 * n) := by
  let P : LucasSequenceParams := ⟨p, -1, by decide⟩
  let a := tripleDixonWeight n
  have hsymm (k : ℕ) (hk : k ≤ 2 * n) : a (2 * n - k) = a k := by
    have hs : (-1 : ℤ) ^ (2 * n - k) = (-1) ^ k := by
      apply mul_right_cancel₀ (pow_ne_zero k (by decide : (-1 : ℤ) ≠ 0))
      rw [← pow_add, ← pow_add, Nat.sub_add_cancel hk, ← two_mul k]
      simp only [pow_mul, neg_one_sq, one_pow]
    have h₁ : (4 * n).choose (2 * n - k) = (4 * n).choose (2 * n + k) := by
      rw [← show 4 * n - (2 * n + k) = 2 * n - k by omega, Nat.choose_symm (by omega)]
    have h₂ : (4 * n).choose (2 * n + (2 * n - k)) = (4 * n).choose k := by
      rw [show 2 * n + (2 * n - k) = 4 * n - k by omega, Nat.choose_symm (by omega)]
    simp only [a, tripleDixonWeight, hs, h₁, h₂, Nat.choose_symm hk]
    ac_rfl
  have hrefl :
      ∑ k ∈ range (2 * n + 1), a k * lucasV P k * lucasU P (2 * n - k) =
        ∑ k ∈ range (2 * n + 1), a k * lucasU P k * lucasV P (2 * n - k) := by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun k hk => ?_
    have hkn := mem_range_succ_iff.mp hk
    rw [Nat.add_sub_cancel, Nat.sub_sub_self hkn, hsymm k hkn]
    ac_rfl
  change (∑ k ∈ range (2 * n + 1), a k * lucasU P k * lucasV P (2 * n - k)) = _
  apply mul_left_cancel₀ (two_ne_zero (α := ℤ))
  calc
    _ = ∑ k ∈ range (2 * n + 1), a k *
          (lucasU P k * lucasV P (2 * n - k) + lucasV P k * lucasU P (2 * n - k)) := by
      rw [two_mul]
      simp only [mul_add, ← mul_assoc, sum_add_distrib, hrefl]
    _ = ∑ k ∈ range (2 * n + 1), a k * (2 * lucasU P (2 * n)) := by
      refine sum_congr rfl fun k hk => ?_
      rw [← two_mul_lucasU_add, Nat.add_sub_cancel' (mem_range_succ_iff.mp hk)]
    _ = _ := by
      rw [← sum_mul, show ∑ k ∈ range (2 * n + 1), a k = _ from tripleDixonWeight_sum n]
      ac_rfl

end MetaMathlibExt
