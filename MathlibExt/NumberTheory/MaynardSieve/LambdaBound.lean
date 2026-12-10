/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.MaynardSieve.AssemblyS1
import MathlibExt.NumberTheory.MaynardSieve.Diagonal.Basic
import MathlibExt.NumberTheory.MaynardSieve.Multiplicative.Asymptotic
import MathlibExt.NumberTheory.MaynardSieve.Multiplicative.Mertens
import Mathlib.Tactic

/-!
# Size of Maynard's sieve weights

For Maynard's smooth choice of `y`, the sieve weights satisfy
`|λ_d| ≤ y_max · e^{200} (1 + log (1 + log (M + 1)))^{98} · (log M + C)^k`, a power of
`log M`.

Source: J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015), 383-413
(numbering of arXiv:1311.4600v3), Section 5, display (5.11) (`λ_max ≪ y_max (log R)^k`).
-/

@[expose] public section

namespace MathlibExt.NumberTheory.MaynardSieve

open Finset

/-- **`∑_{u ≤ M} μ(u)² / φ(u) ≤ log M + 17 e² + 1`** for `M ≥ 1` (from the one-dimensional
asymptotic with modulus `1`). -/
theorem sumInvTotient_le {M : ℕ} (hM : 1 ≤ M) :
    sumInvTotient M ≤ Real.log M + (17 * Real.exp 2 + 1) := by
  have h := abs_sum_moebius_sq_div_totient_sub_le' (M := 1) le_rfl
    (x := M) (by exact_mod_cast hM)
  simp only [Nat.coprime_one_right_eq_true, Finset.filter_true, Nat.floor_natCast,
    Nat.totient_one, Nat.cast_one, div_one, one_mul, Nat.primeFactors_one, Finset.sum_empty,
    add_zero, mul_one] at h
  have := (le_abs_self _).trans h
  unfold sumInvTotient
  linarith

/-- **Size of Maynard's `λ_d`.** If `|F| ≤ C_F`, `M ≥ 1` and `y_r = F(log r / L)` on its support,
then `|λ_d| ≤ C_F · e^{200} (1 + log (1 + log (M + 1)))^{98} · (log M + 17 e² + 1)^k` for every
`d` (Maynard, *Small gaps between primes*, arXiv:1311.4600v3, display (5.11)). -/
theorem abs_sieveLambda_maynardY_le {k : ℕ} {F : (Fin k → ℝ) → ℝ} {CF : ℝ}
    (hCF : ∀ x, |F x| ≤ CF) (L : ℝ) {M : ℕ} (hM : 1 ≤ M) (W : ℕ) (d : Fin k → ℕ) :
    |sieveLambda M (maynardY k F L M W) d| ≤
      CF * (Real.exp 200 * (1 + Real.log (1 + Real.log ((M : ℝ) + 1))) ^ 98) *
        (Real.log M + (17 * Real.exp 2 + 1)) ^ k := by
  have hy := isSieveSupported_maynardY k F L M W
  have hCF0 : 0 ≤ CF := (abs_nonneg _).trans (hCF 0)
  have hT0 : 0 ≤ sumInvTotient M :=
    sum_nonneg fun u _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have hlogM : 0 ≤ Real.log (1 + Real.log ((M : ℝ) + 1)) :=
    Real.log_nonneg (by have := Real.log_nonneg (show (1 : ℝ) ≤ M + 1 by linarith); linarith)
  by_cases hl : sieveLambda M (maynardY k F L M W) d = 0
  · rw [hl, abs_zero]
    have : 0 ≤ Real.log M + (17 * Real.exp 2 + 1) := by
      have := Real.log_natCast_nonneg M; positivity
    positivity
  obtain ⟨hdB, hdsq, -, hdM⟩ := sieveLambda_support hy hl
  have hd0 : ∀ i, d i ≠ 0 := fun i => by
    have := (mem_sieveBox.mp hdB i).1; omega
  have hprod : ∏ i, ((d i : ℝ) / ((d i).totient : ℝ)) =
      ((∏ i, d i : ℕ) : ℝ) / ((∏ i, d i).totient : ℝ) := by
    rw [totient_prod_of_pairwise _ _ fun i _ j _ hij => coprime_apply_of_squarefree_prod hdsq hij]
    push_cast
    rw [Finset.prod_div_distrib]
  have hP1 : 1 ≤ ∏ i, d i := Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr
    fun i _ => hd0 i)
  have hratio : ∏ i, ((d i : ℝ) / ((d i).totient : ℝ)) ≤
      Real.exp 200 * (1 + Real.log (1 + Real.log ((M : ℝ) + 1))) ^ 98 := by
    rw [hprod]
    refine (self_div_totient_le hP1).trans ?_
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ 98) (Real.exp_pos _).le
    · have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + Real.log ((∏ i, d i : ℕ) + 1) by
        have := Real.log_nonneg (show (1 : ℝ) ≤ (∏ i, d i : ℕ) + 1 by
          have : (0 : ℝ) ≤ (∏ i, d i : ℕ) := Nat.cast_nonneg _
          linarith)
        linarith)
      linarith
    · have hle : ((∏ i, d i : ℕ) : ℝ) ≤ M := by exact_mod_cast hdM
      have h1 : Real.log ((∏ i, d i : ℕ) + 1) ≤ Real.log ((M : ℝ) + 1) :=
        Real.log_le_log (by positivity) (by linarith)
      have h2 := Real.log_nonneg (show (1 : ℝ) ≤ (∏ i, d i : ℕ) + 1 by
        have : (0 : ℝ) ≤ (∏ i, d i : ℕ) := Nat.cast_nonneg _
        linarith)
      have h3 : Real.log (1 + Real.log ((∏ i, d i : ℕ) + 1)) ≤
          Real.log (1 + Real.log ((M : ℝ) + 1)) := Real.log_le_log (by linarith) (by linarith)
      linarith
  refine (abs_sieveLambda_le' hy (abs_maynardY_le hCF L M W) d).trans ?_
  have hratio0 : 0 ≤ ∏ i, ((d i : ℝ) / ((d i).totient : ℝ)) :=
    Finset.prod_nonneg fun i _ => by positivity
  gcongr
  exact sumInvTotient_le hM

end MathlibExt.NumberTheory.MaynardSieve
