/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.HeckeMultiplicative
public import Mathlib.NumberTheory.EulerProduct.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The Euler product of `∑ |Λ(n)|² n^{-σ}`, truncated

* `MetaMathlibExt.RankinEulerProduct.sum_log_le`: for the multiplicative terms
  `F(n) = |Λ(n)|² n^{-σ}` (`n` prime to `N`), `∑_{p < B} log ∑_e F(p ^ e) ≤ log ∑_n F(n)`;
* `MetaMathlibExt.RankinEulerProduct.summable_and_tsum_le`: `∑_n F(n)` converges and is at most
  `|c m|⁻² m^σ ∑_n |c n|² n^{-σ}` when `c (m n) = c m Λ(n)` for `n` prime to `N`.
-/

@[expose] public section
open MetaMathlibExt.HeckeMultiplicative

namespace MetaMathlibExt.RankinEulerProduct

variable {a b : ℕ → ℂ} {N : ℕ}

/-- For `a b : ℕ → ℂ`, `N : ℕ` and `σ : ℝ`, the terms `F(n) = ‖Λ(n)‖² n^{-σ}` when `n` is prime
to `N`, and `F(n) = 0` otherwise, where `Λ = heckeMult a b` is the multiplicative function with
`Λ(p ^ r) = heckeSeq (a p) (b p) r` at prime powers. -/
noncomputable def eulerTerm (a b : ℕ → ℂ) (N : ℕ) (σ : ℝ) (n : ℕ) : ℝ :=
  if n.Coprime N then ‖heckeMult a b n‖ ^ 2 * (n : ℝ) ^ (-σ) else 0

theorem eulerTerm_nonneg (σ : ℝ) (n : ℕ) : 0 ≤ eulerTerm a b N σ n := by
  unfold eulerTerm; split_ifs <;> positivity

theorem eulerTerm_one (σ : ℝ) : eulerTerm a b N σ 1 = 1 := by
  simp [eulerTerm, heckeMult]

theorem eulerTerm_zero {σ : ℝ} (hσ : 0 < σ) : eulerTerm a b N σ 0 = 0 := by
  simp [eulerTerm, Real.zero_rpow (neg_ne_zero.2 hσ.ne')]

theorem eulerTerm_mul (σ : ℝ) {m n : ℕ} (h : m.Coprime n) :
    eulerTerm a b N σ (m * n) = eulerTerm a b N σ m * eulerTerm a b N σ n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Nat.coprime_zero_left] at h; subst h; simp [eulerTerm_one]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.coprime_zero_right] at h; subst h; simp [eulerTerm_one]
  unfold eulerTerm
  by_cases hmN : m.Coprime N <;> by_cases hnN : n.Coprime N
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (Nat.coprime_mul_iff_left.2 ⟨hmN, hnN⟩)),
      ite_eq_left_of_eq_true _ _ (eq_true hmN), ite_eq_left_of_eq_true _ _ (eq_true hnN),
      heckeMult_mul a b hm.ne' hn.ne' h, norm_mul, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    ring
  · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h' ↦ hnN (Nat.coprime_mul_iff_left.1 h').2),
      ite_eq_right_of_eq_false _ _ (eq_false hnN), mul_zero]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h' ↦ hmN (Nat.coprime_mul_iff_left.1 h').1),
      ite_eq_right_of_eq_false _ _ (eq_false hmN), zero_mul]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h' ↦ hmN (Nat.coprime_mul_iff_left.1 h').1),
      ite_eq_right_of_eq_false _ _ (eq_false hmN), zero_mul]

-- `e ↦ F(p ^ e)` is summable for a prime `p` when `F` is.
theorem summable_pow {σ : ℝ} (hF : Summable (eulerTerm a b N σ)) {p : ℕ} (hp : p.Prime) :
    Summable fun e ↦ eulerTerm a b N σ (p ^ e) :=
  hF.comp_injective (Nat.pow_right_injective hp.two_le)

-- Each local factor `∑_e F(p ^ e)` is at least `1`.
theorem one_le_tsum_pow {σ : ℝ} (hF : Summable (eulerTerm a b N σ)) {p : ℕ} (hp : p.Prime) :
    1 ≤ ∑' e, eulerTerm a b N σ (p ^ e) := by
  have := (summable_pow hF hp).le_tsum 0 fun e _ ↦ eulerTerm_nonneg σ _
  rwa [pow_zero, eulerTerm_one] at this

/-- **The Euler product, truncated.** For `a b : ℕ → ℂ`, `N : ℕ` and `σ : ℝ` such that
`n ↦ eulerTerm a b N σ n` is summable, and every `B : ℕ`,
`∑_{p < B prime} log ∑_{e ≥ 0} F(p ^ e) ≤ log ∑_{n ≥ 0} F(n)`, with `F = eulerTerm a b N σ`. -/
theorem sum_log_le {σ : ℝ} (hF : Summable (eulerTerm a b N σ)) (B : ℕ) :
    ∑ p ∈ B.primesBelow, Real.log (∑' e, eulerTerm a b N σ (p ^ e)) ≤
      Real.log (∑' n, eulerTerm a b N σ n) := by
  have hF' : Summable fun n ↦ ‖eulerTerm a b N σ n‖ :=
    hF.congr fun n ↦ (Real.norm_of_nonneg (eulerTerm_nonneg σ n)).symm
  have hprod := EulerProduct.prod_primesBelow_tsum_eq_tsum_smoothNumbers (eulerTerm_one σ)
    (fun h ↦ eulerTerm_mul σ h) hF' B
  have hpos : ∀ p ∈ B.primesBelow, 0 < ∑' e, eulerTerm a b N σ (p ^ e) := fun p hp ↦
    lt_of_lt_of_le one_pos (one_le_tsum_pow hF (Nat.prime_of_mem_primesBelow hp))
  rw [← Real.log_prod (fun p hp ↦ (hpos p hp).ne'), hprod]
  refine Real.log_le_log ?_ (Summable.tsum_subtype_le _ _ (eulerTerm_nonneg σ) hF)
  rw [← hprod]
  exact Finset.prod_pos hpos

variable {c : ℕ → ℂ}

-- `F(n) ≤ |c m|⁻² m^σ |c (m n)|² (m n)^{-σ}` when `c (m n) = c m Λ(n)` for `n` prime to `N`.
theorem eulerTerm_le {σ : ℝ} (hσ : 0 < σ) {m : ℕ} (hm0 : m ≠ 0) (hcm : c m ≠ 0)
    (hmul : ∀ n : ℕ, n ≠ 0 → n.Coprime N → c (m * n) = c m * heckeMult a b n) (n : ℕ) :
    eulerTerm a b N σ n ≤
      (‖c m‖ ^ 2)⁻¹ * (m : ℝ) ^ σ * (‖c (m * n)‖ ^ 2 * ((m * n : ℕ) : ℝ) ^ (-σ)) := by
  have hR : 0 ≤ (‖c m‖ ^ 2)⁻¹ * (m : ℝ) ^ σ * (‖c (m * n)‖ ^ 2 * ((m * n : ℕ) : ℝ) ^ (-σ)) := by
    positivity
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [eulerTerm_zero hσ]; exact hR
  unfold eulerTerm
  split_ifs with hnN
  · rw [hmul n hn.ne' hnN, norm_mul, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), Real.rpow_neg (Nat.cast_nonneg m)]
    have hm : (0 : ℝ) < (m : ℝ) ^ σ :=
      Real.rpow_pos_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hm0) σ
    have hc : (0 : ℝ) < ‖c m‖ ^ 2 := by positivity
    apply le_of_eq
    field_simp
  · exact hR

/-- Let `σ > 0`, `a b c : ℕ → ℂ`, `N : ℕ` and `m ≠ 0` with `c m ≠ 0` and
`c (m n) = c m · heckeMult a b n` for every `n ≠ 0` prime to `N`. If
`∑_n ‖c n‖² n^{-σ}` converges, then `F = eulerTerm a b N σ` is summable and
`∑_n F(n) ≤ ‖c m‖⁻² m^σ ∑_n ‖c n‖² n^{-σ}`. -/
theorem summable_and_tsum_le {σ : ℝ} (hσ : 0 < σ) {m : ℕ} (hm0 : m ≠ 0) (hcm : c m ≠ 0)
    (hmul : ∀ n : ℕ, n ≠ 0 → n.Coprime N → c (m * n) = c m * heckeMult a b n)
    (hg : Summable fun n : ℕ ↦ ‖c n‖ ^ 2 * (n : ℝ) ^ (-σ)) :
    Summable (eulerTerm a b N σ) ∧ ∑' n, eulerTerm a b N σ n ≤
      (‖c m‖ ^ 2)⁻¹ * (m : ℝ) ^ σ * ∑' n : ℕ, ‖c n‖ ^ 2 * (n : ℝ) ^ (-σ) := by
  have hgm : Summable fun n : ℕ ↦ ‖c (m * n)‖ ^ 2 * ((m * n : ℕ) : ℝ) ^ (-σ) :=
    hg.comp_injective (mul_right_injective₀ hm0)
  have hle := eulerTerm_le (a := a) (b := b) (N := N) hσ hm0 hcm hmul
  have hsum : Summable (eulerTerm a b N σ) :=
    Summable.of_nonneg_of_le (eulerTerm_nonneg σ) hle (hgm.mul_left _)
  refine ⟨hsum, (hsum.tsum_le_tsum hle (hgm.mul_left _)).trans ?_⟩
  rw [tsum_mul_left]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← tsum_range (fun y : ℕ ↦ ‖c y‖ ^ 2 * (y : ℝ) ^ (-σ)) (mul_right_injective₀ hm0)]
  exact Summable.tsum_subtype_le _ _ (fun n ↦ by positivity) hg

end MetaMathlibExt.RankinEulerProduct
