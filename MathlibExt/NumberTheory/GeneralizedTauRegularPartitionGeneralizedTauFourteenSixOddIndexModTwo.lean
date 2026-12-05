/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import MathlibExt.NumberTheory.GeneralizedTau
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import MathlibExt.NumberTheory.FourRegularPartitionParity
import MathlibExt.NumberTheory.GeneralizedTauRegularPartitionCardPrimeRegularModEqGeneralizedTauPred
import MathlibExt.NumberTheory.GeneralizedTauCoprime
import MathlibExt.NumberTheory.GeneralizedTauPrimePower
import MathlibExt.NumberTheory.GeneralizedTauTwoMulPrimeAddOne
import MathlibExt.NumberTheory.RamanujanTauModTwentyFive
import MathlibExt.NumberTheory.RamanujanTauModSeven

/-!
# Parity of `τ₁₄` and `τ₆` at odd arguments

For a positive integer `n`, `τ₁₄(2n + 1)` is congruent modulo `2` to the number of partitions
of `n` with no part divisible by `8`, and `τ₆(2n + 1)` is odd if and only if `n` is a triangular
number. Both parts halve an even exponent: `τ_{2k}(2n + 1) ≡ τ_k(n + 1) (mod 2)` by Frobenius
on the Euler product, and then the `8`-regular and `4`-regular partition congruences identify
the two residues.

## References

* S. Sriram and A. David Christopher, *Congruences Relating Regular Partition Functions, a
  Generalized Tau Function, and Partition Function Weighted Composition Sums*, INTEGERS 24 (2024),
  Article A39 (arXiv:2509.26559), Theorem 4.
-/

namespace MetaMathlibExt

open PowerSeries

-- Doubling the exponent and the index preserves the residue mod 2.
private theorem generalizedTau_two_mul_odd_modEq (k n : ℕ) :
    generalizedTau ((2 * k : ℕ) : ℤ) (2 * n + 1) ≡ generalizedTau (k : ℤ) (n + 1) [ZMOD 2] := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hF : PowerSeries.map (Int.castRingHom (ZMod 2)) (pentagonalSeries ℤ ^ (2 * k))
      = PowerSeries.map (Int.castRingHom (ZMod 2))
        (PowerSeries.expand 2 two_ne_zero (pentagonalSeries ℤ ^ k)) := by
    rw [mul_comm 2 k, pow_mul, map_pow, ← map_frobenius_expand 2 two_ne_zero,
      ZMod.frobenius_zmod, map_id, id_eq, map_expand]
  simp only [generalizedTau_natCast, coeff_succ_X_mul]
  apply (ZMod.intCast_eq_intCast_iff _ _ 2).mp
  change (Int.castRingHom (ZMod 2)) _ = (Int.castRingHom (ZMod 2)) _
  simp only [← coeff_map, hF]
  simp only [coeff_map, coeff_expand_mul]

-- A congruence mod 2 preserves oddness.
private theorem odd_iff_odd_of_modEq_two {a b : ℤ} (h : a ≡ b [ZMOD 2]) :
    Odd a ↔ Odd b := by
  rw [Int.modEq_iff_dvd] at h
  obtain ⟨c, hc⟩ := h
  constructor <;> rintro ⟨k, rfl⟩
  · exact ⟨k + c, by omega⟩
  · exact ⟨k - c, by omega⟩

@[expose] public section

/-- **Parity of $\tau_{14}$ and $\tau_6$ at odd arguments.** Let $\tau_k(m)$ be the generalized
tau function, the coefficient of $q^m$ in $q \prod_{j \ge 1} (1 - q^j)^k$, and let $R_8(n)$ be
the number of partitions of $n$ in which no part is divisible by $8$. For every positive integer
$n$: (a) $\tau_{14}(2n + 1) \equiv R_8(n) \pmod 2$; (b) $\tau_6(2n + 1)$ is odd if and only if
$n$ is a triangular number, that is, $n = m(m + 1)/2$ for some natural number $m$.

Source: S. Sriram and A. David Christopher, *Congruences Relating Regular Partition Functions, a
Generalized Tau Function, and Partition Function Weighted Composition Sums*, INTEGERS 24 (2024),
Article A39, Theorem 4 (`integers-2024-A39-thm-4`). -/
public theorem generalizedTau_fourteen_six_odd_index_mod_two (n : ℕ) (hn : 0 < n) :
    generalizedTau 14 (2 * n + 1) ≡ ((Nat.Partition.restricted (n) (¬ 8 ∣ ·)).card : ℤ) [ZMOD 2] ∧
      (Odd (generalizedTau 6 (2 * n + 1)) ↔ ∃ m : ℕ, n = m * (m + 1) / 2) := by
  constructor
  · have h14 := generalizedTau_two_mul_odd_modEq 7 n
    rw [show ((2 * 7 : ℕ) : ℤ) = 14 by norm_num, show ((7 : ℕ) : ℤ) = 7 by simp] at h14
    have hR := card_two_pow_regular_modEq_generalizedTau 3 (by decide) n
    rw [show (2 : ℕ) ^ 3 = 8 by decide, show (2 : ℤ) ^ 3 - 1 = 7 by norm_num] at hR
    exact h14.trans hR.symm
  · have h6 := generalizedTau_two_mul_odd_modEq 3 n
    rw [show ((2 * 3 : ℕ) : ℤ) = 6 by norm_num, show ((3 : ℕ) : ℤ) = 3 by simp] at h6
    have hR := card_two_pow_regular_modEq_generalizedTau 2 (by decide) n
    rw [show (2 : ℕ) ^ 2 = 4 by decide, show (2 : ℤ) ^ 2 - 1 = 3 by norm_num] at hR
    calc Odd (generalizedTau 6 (2 * n + 1))
        _ ↔ Odd (generalizedTau 3 (n + 1)) := odd_iff_odd_of_modEq_two h6
        _ ↔ Odd (((Nat.Partition.restricted n (¬ 4 ∣ ·)).card : ℤ)) :=
          (odd_iff_odd_of_modEq_two hR).symm
        _ ↔ Odd (Nat.Partition.restricted n (¬ 4 ∣ ·)).card := Int.odd_natCast _
        _ ↔ ∃ m : ℕ, n = m * (m + 1) / 2 := odd_card_four_regular_iff_triangular n hn

end

end MetaMathlibExt
