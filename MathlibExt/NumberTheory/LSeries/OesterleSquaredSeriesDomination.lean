/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.NumberTheory.Divisors

/-!
# The squared series dominates `Ψ(s + 1/2) G(U*, s + 1/2)`, coefficientwise

In Oesterlé's §3.4 the Dirichlet series `Ψ(s + 1/2) G(U*, s + 1/2)` is dominated, coefficient by
coefficient, by `ζ(2s)² (B(s)² - Σ_{a(q) a(q') < U} (a(q) a(q'))^{-s})`, where
`B(s) = ζ_K(s)/ζ(2s)` is a sum over reduced forms and the deleted terms are the products of their
leading parts. This module states that domination for the coefficients of Dirichlet series: the
coefficients of `G(U*, ·)` are those of `G` at the integers with a prime factor `p ≥ U` and `0`
elsewhere, `|ψ_n| ≤ z_n`, `|g_n| ≤ (b ⋆ b)_n`, and the deleted part is `(b₀ ⋆ b₀)_n` for `n < U`,
where `0 ≤ b₀ ≤ b`.

## Proof

An integer with a prime factor `p ≥ U` is at least `U`, so the deleted part vanishes there, and
elsewhere the coefficient of `G(U*, ·)` is `0`. The deleted part is at most `(b ⋆ b)_n`, as
`0 ≤ b₀ ≤ b`. The bound on the Dirichlet convolution then follows term by term.
-/

@[expose] public section

namespace MetaMathlibExt

-- A positive integer with a prime factor `p ≥ U` is at least `U`.
private theorem le_of_prime_dvd {U : ℝ} {m : ℕ} (hm : m ≠ 0)
    (h : ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ U ≤ p) : U ≤ m := by
  obtain ⟨p, -, hpm, hUp⟩ := h
  exact hUp.trans (by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hpm)

open Classical in
/-- **The squared series dominates `Ψ(s + 1/2) G(U*, s + 1/2)`, coefficientwise.** Let `U` be
real, let `ψ_n, g_n` be complex numbers and `z_n, b_n, b₀_n` real numbers with `z_n ≥ 0`,
`0 ≤ b₀_n ≤ b_n`, `|ψ_n| ≤ z_n` and `|g_n| ≤ (b ⋆ b)_n = Σ_{kl = n} b_k b_l`. Let `g*_n = g_n` if
`n` has a prime factor `p ≥ U` and `g*_n = 0` otherwise (the coefficients of `G(U*, s)`), and let
`e_n = (b ⋆ b)_n - (b₀ ⋆ b₀)_n` for `n < U` and `e_n = (b ⋆ b)_n` for `n ≥ U`. Then for every `n`,
$$\Bigl|\sum_{kl = n} \psi_k\, g^*_l\Bigr| \le \sum_{kl = n} z_k\, e_l
  \qquad\text{and}\qquad 0 \le \sum_{kl = n} z_k\, e_l.$$

In Oesterlé's application `ψ_n`, `g_n` are the coefficients of `Ψ(s + 1/2)`, `G(s + 1/2)`; by his
condition (C1) one may take for `z_n` the coefficients of `ζ(2s)²` and for `b_n` those of
`ζ_K(s)/ζ(2s) = Σ_q (a(q)^{-s} + Σ_{gcd(m,n)=1} q(m, n)^{-s})` (his (1.3.2)), with `b₀_n` those of
`Σ_q a(q)^{-s}`. Then `Σ_{kl=n} z_k e_l` are the coefficients of his series `φ`, the square of
`Σ_q (a(q)^{-s} ζ(2s) + Σ_{(m,n)} q(m, n)^{-s})` (his (1.3.1)) less the terms
`a(q)^{-s} a(q')^{-s} ζ(2s)²` with `a(q) a(q') < U`.

Source: J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, §3.4 (pp. 316–317). -/
theorem norm_sum_mul_tail_le_sum_mul_squared_sub_deleted (U : ℝ) {ψ g : ℕ → ℂ}
    {z b b₀ : ℕ → ℝ} (hz : ∀ n, 0 ≤ z n) (hb₀ : ∀ n, 0 ≤ b₀ n) (hb₀b : ∀ n, b₀ n ≤ b n)
    (hψ : ∀ n, ‖ψ n‖ ≤ z n)
    (hg : ∀ n, ‖g n‖ ≤ ∑ x ∈ n.divisorsAntidiagonal, b x.1 * b x.2) (n : ℕ) :
    ‖∑ x ∈ n.divisorsAntidiagonal,
        ψ x.1 * (if ∃ p : ℕ, p.Prime ∧ p ∣ x.2 ∧ U ≤ p then g x.2 else 0)‖ ≤
      ∑ x ∈ n.divisorsAntidiagonal, z x.1 *
        (∑ y ∈ x.2.divisorsAntidiagonal, b y.1 * b y.2 -
          if (x.2 : ℝ) < U then ∑ y ∈ x.2.divisorsAntidiagonal, b₀ y.1 * b₀ y.2 else 0) ∧
    0 ≤ ∑ x ∈ n.divisorsAntidiagonal, z x.1 *
        (∑ y ∈ x.2.divisorsAntidiagonal, b y.1 * b y.2 -
          if (x.2 : ℝ) < U then ∑ y ∈ x.2.divisorsAntidiagonal, b₀ y.1 * b₀ y.2 else 0) := by
  -- `e_m ≥ 0` and `‖g*_m‖ ≤ e_m` for every `m ≠ 0`.
  set e : ℕ → ℝ := fun m : ℕ => ∑ y ∈ m.divisorsAntidiagonal, b y.1 * b y.2 -
    if (m : ℝ) < U then ∑ y ∈ m.divisorsAntidiagonal, b₀ y.1 * b₀ y.2 else 0 with he
  have hbb : ∀ m : ℕ, 0 ≤ ∑ y ∈ m.divisorsAntidiagonal, b y.1 * b y.2 := fun m =>
    Finset.sum_nonneg fun y _ =>
      mul_nonneg ((hb₀ _).trans (hb₀b _)) ((hb₀ _).trans (hb₀b _))
  have he0 : ∀ m : ℕ, 0 ≤ e m := by
    intro m
    simp only [he]
    split_ifs
    · rw [sub_nonneg]
      exact Finset.sum_le_sum fun y _ =>
        mul_le_mul (hb₀b _) (hb₀b _) (hb₀ _) ((hb₀ _).trans (hb₀b _))
    · rw [sub_zero]; exact hbb m
  have hge : ∀ m : ℕ, m ≠ 0 → ‖(if ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ U ≤ p then g m else 0)‖ ≤ e m := by
    intro m hm
    split_ifs with h
    · have hU : ¬ (m : ℝ) < U := not_lt.2 (le_of_prime_dvd hm h)
      simp only [he, hU, ite_false, sub_zero]
      exact hg m
    · rw [norm_zero]; exact he0 m
  refine ⟨?_, Finset.sum_nonneg fun x _ => mul_nonneg (hz _) (he0 _)⟩
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x hx => ?_)
  rw [norm_mul]
  exact mul_le_mul (hψ _) (hge _ (Nat.ne_zero_of_mem_divisorsAntidiagonal hx).2) (norm_nonneg _)
    (hz _)

end MetaMathlibExt
