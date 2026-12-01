/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.IsPrimePow
public import Mathlib.RingTheory.Radical.Basic
public import MathlibExt.NumberTheory.ReducedResidueLongestAP
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.ReducedResidueLongestAPIsGreatestLongestAPLength
import MathlibExt.NumberTheory.ReducedResidueLongestAPLongestAPLengthMinOfNotSquarefreeOfNotIsPrimePow

/-!
# Longest progressions of absolute least residues for nonsquarefree moduli

For `n > 1` that is neither squarefree nor a prime power, the longest arithmetic progression
in the absolute least reduced residues has length `max (n / rad n) (p - 1)`, where `rad n` is
the product of the distinct prime factors and `p` is the largest prime factor of `n`.
The upper bound and first lower bound hold in every window. For the centered window, the
terms `-p + i * (rad n / p)` for `1 ≤ i < p` give the other lower bound.

## References

* Chaninat Phothila, Natthakan Thoket and Narakorn Rompurk Kanasri, *Length of the Longest
  Arithmetic Progressions in a Certain Reduced Residue System*, INTEGERS 26 (2026), Article A6,
  pp. 1–19, Theorem 1, p. 4 (odd case, pp. 8–9; even case, pp. 11–12). The bounds for arbitrary
  windows are Theorems 2 and 3, pp. 14–15. https://math.colgate.edu/~integers/aa6/aa6.pdf
* P. Pongsriiam, *Longest arithmetic progressions in reduced residue systems*, Journal of
  Number Theory 183 (2018), pp. 309–325, Lemma 2.1, credited in Article A6 as a precursor to
  the fixed-difference bound used in the window maximum.
-/

namespace MetaMathlibExt

open UniqueFactorizationMonoid

/-- **Longest progressions of absolute least residues: neither squarefree nor prime power.** Let
$n > 1$ be a natural number that is neither squarefree nor a prime power, let
$\operatorname{rad}(n)$ be the product of the distinct primes dividing $n$ and $P$ the largest
prime factor of $n$, and let $g(n)$ be the length of the longest arithmetic progression in the
absolute least reduced residue system modulo $n$. Then
$g(n) = \max(n / \operatorname{rad}(n), P - 1)$.

Source: Chaninat Phothila, Natthakan Thoket and Narakorn Rompurk Kanasri, *Length of the Longest
Arithmetic Progressions in a Certain Reduced Residue System*, INTEGERS 26 (2026), Article A6,
Theorem 1 (`integers-2026-A6-thm-1`). -/
public theorem absLeastAPLength_of_not_squarefree_of_not_isPrimePow {n : ℕ} (hn : 1 < n)
    (hsq : ¬ Squarefree n) (hpp : ¬ IsPrimePow n) :
    absLeastAPLength n = max (n / radical n) (n.primeFactors.sup id - 1) := by
  unfold absLeastAPLength
  refine le_antisymm ((isGreatest_longestAPLength hn).2 (Set.mem_range_self _))
    (max_le ((longestAPLength_min_of_not_squarefree_of_not_isPrimePow hn hsq hpp).1.1 _) ?_)
  obtain ⟨p, hpmem, hpsup⟩ := Finset.exists_mem_eq_sup _ (Nat.nonempty_primeFactors.mpr hn) id
  change n.primeFactors.sup id = p at hpsup
  rw [hpsup]
  have hp := Nat.prime_of_mem_primeFactors hpmem
  let r := radical n
  let d := r / p
  have hr : 0 < r := Nat.radical_pos n
  have hpr : p ∣ r := by
    rw [show r = radical n from rfl, Nat.radical_eq_prod_primeFactors]
    exact Finset.dvd_prod_of_mem _ hpmem
  have hd : 0 < d := Nat.div_pos (Nat.le_of_dvd hr hpr) hp.pos
  have hdp : d * p = r := Nat.div_mul_cancel hpr
  have hsr : Squarefree r := squarefree_radical
  have hpd : p.Coprime d := (Nat.coprime_of_squarefree_mul (hdp.symm ▸ hsr)).symm
  have hqmul : (n / r) * r = n := Nat.div_mul_cancel radical_dvd_self
  have hq : 2 ≤ n / r := by
    generalize n / r = k at hqmul ⊢
    by_contra! hk
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · simp at hqmul
      omega
    · simp only [one_mul] at hqmul
      exact hsq (hqmul ▸ hsr)
  have hrn : 2 * r ≤ n := hqmul ▸ Nat.mul_le_mul_right r hq
  have hrhalf : (r : ℚ) ≤ (n : ℚ) / 2 := by
    have h : 2 * (r : ℚ) ≤ (n : ℚ) := by exact_mod_cast hrn
    linarith
  have hceil_lo : (r : ℤ) ≤ ⌈(n : ℚ) / 2⌉ := by
    exact_mod_cast hrhalf.trans (Int.le_ceil ((n : ℚ) / 2))
  have hceil_hi : ⌈(n : ℚ) / 2⌉ ≤ (n : ℤ) - r := by
    apply Int.ceil_le.mpr
    push_cast
    linarith
  have hcop_pd : IsCoprime (p : ℤ) (d : ℤ) := by
    apply Int.isCoprime_iff_nat_coprime.mpr
    simpa only [Int.natAbs_natCast] using hpd
  unfold longestAPLength
  refine le_csSup ⟨n, fun _ ⟨_, _, he, hw⟩ => apLength_le he hw⟩
    ⟨-(p : ℤ) + d, d, hd, fun i hi => ?_⟩
  let j := i + 1
  have hj : j < p := by dsimp [j]; omega
  rw [show -(p : ℤ) + d + (i : ℤ) * d = -(p : ℤ) + (j : ℤ) * d by
    simp only [j, Nat.cast_add, Nat.cast_one]; ring]
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
  · have hpr' : (p : ℤ) ≤ r := by exact_mod_cast Nat.le_of_dvd hr hpr
    have hjd : 0 < (j : ℤ) * d := by dsimp [j]; positivity
    omega
  · have hjd : j * d < r := by
      rw [← hdp, mul_comm d p]
      exact Nat.mul_lt_mul_of_pos_right hj hd
    have hjd' : (j : ℤ) * d < r := by exact_mod_cast hjd
    have hp' : (0 : ℤ) < p := by exact_mod_cast hp.pos
    omega
  · have hcop_jp : IsCoprime (j : ℤ) (p : ℤ) := by
      apply Int.isCoprime_iff_nat_coprime.mpr
      have hnp : ¬ p ∣ j := Nat.not_dvd_of_pos_of_lt (by dsimp [j]; omega) hj
      simpa only [Int.natAbs_natCast] using (hp.coprime_iff_not_dvd.mpr hnp).symm
    have hcop_p : IsCoprime (-(p : ℤ) + (j : ℤ) * d) (p : ℤ) := by
      rw [add_comm]
      simpa only [neg_mul, one_mul] using
        (hcop_jp.mul_left hcop_pd.symm).add_mul_right_left (-1)
    have hcop_d : IsCoprime (-(p : ℤ) + (j : ℤ) * d) (d : ℤ) :=
      hcop_pd.neg_left.add_mul_right_left _
    have hcop_r : IsCoprime (-(p : ℤ) + (j : ℤ) * d) (r : ℤ) := by
      rw [← hdp, Nat.cast_mul]
      exact hcop_d.mul_right hcop_p
    apply Int.isCoprime_iff_gcd_eq_one.mp
    apply (hcop_r.pow_right (n := n)).of_isCoprime_of_dvd_right
    exact_mod_cast Nat.dvd_radical_pow_self (show n ≠ 0 by omega)

end MetaMathlibExt
