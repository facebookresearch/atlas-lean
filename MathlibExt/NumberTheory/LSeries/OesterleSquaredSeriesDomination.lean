/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LSeries.Convolution
public import Mathlib.NumberTheory.SmoothNumbers
public import Mathlib.Analysis.Complex.Basic

/-!
# The squared series dominates `Ψ(s + 1/2) G(U*, s + 1/2)`, coefficientwise

In Oesterlé's §3.4 the Dirichlet series `Ψ(s + 1/2) G(U*, s + 1/2)` is dominated, coefficient by
coefficient, by `ζ(2s)² (B(s)² - Σ_{a(q) a(q') < U} (a(q) a(q'))^{-s})`, where
`B(s) = ζ_K(s)/ζ(2s)` is a sum over reduced forms and the deleted terms are the products of their
leading parts. This module states that domination for the coefficients of Dirichlet series, with
Mathlib's Dirichlet convolution `⍟`: the coefficients of `G(U*, ·)` are those of `G` off the
`⌈U⌉₊`-smooth numbers and `0` on them, `|ψ_n| ≤ z_n`, `|g_n| ≤ (b ⍟ b)_n`, and the deleted part is
`(b₀ ⍟ b₀)_n` for `n < U`, where `0 ≤ b₀ ≤ b`, all for `n ≥ 1`.

## Proof

A positive integer that is not `⌈U⌉₊`-smooth is at least `⌈U⌉₊ ≥ U` (`Nat.smoothNumbers_compl`),
so the deleted part vanishes there, and on the smooth numbers the coefficient of `G(U*, ·)` is `0`.
The deleted part is at most `(b ⍟ b)_n`, as `0 ≤ b₀ ≤ b`. The bound on the Dirichlet convolution
then follows term by term.
-/

@[expose] public section

namespace MetaMathlibExt

open scoped LSeries.notation

/-- **The squared series dominates `Ψ(s + 1/2) G(U*, s + 1/2)`, coefficientwise.** Let `U` be
real, let `ψ_n, g_n` be complex numbers and `z_n, b_n, b₀_n` real numbers such that, for every
`n ≥ 1`, `0 ≤ b₀_n ≤ b_n`, `|ψ_n| ≤ z_n` and `|g_n| ≤ (b ⍟ b)_n = Σ_{kl = n} b_k b_l`. Let
`g*_n = 0` if `n` is `⌈U⌉₊`-smooth (every prime factor of `n` is `< U`) and `g*_n = g_n`
otherwise, and let `e_n = (b ⍟ b)_n - (b₀ ⍟ b₀)_n` for `n < U` and `e_n = (b ⍟ b)_n` for
`n ≥ U`. Then for every `n`,
$$\Bigl|\sum_{kl = n} \psi_k\, g^*_l\Bigr| \le \sum_{kl = n} z_k\, e_l.$$

In Oesterlé's application, `ψ_n` and `g_n` are the coefficients of `Ψ(s + 1/2)` and `G(s + 1/2)`.
Since `G = ∏_p G_p` is an Euler product (his condition (C2)), `G(U, s) = ∏_{p < U} G_p(s)` has the
coefficients of `G` on the `⌈U⌉₊`-smooth numbers and `0` elsewhere, so by his (3.1.2)–(3.1.3) the
`g*_n` are the coefficients of `G(U*, s + 1/2) = G(s + 1/2) - G(U, s + 1/2)`. Let `-d` be a
fundamental discriminant with `d > 4`, `K = ℚ(√-d)`, let `q` run over the reduced positive definite
forms of discriminant `-d`, and let `a(q)` be the first coefficient of `q`. By his condition (C1)
one may take for `z_n` the coefficients of `ζ(2s)²` and for `b_n` those of
`ζ_K(s)/ζ(2s) = Σ_q (a(q)^{-s} + Σ_{(m, m') ∈ ℤ × ℕ*, gcd(m, m') = 1} q(m, m')^{-s})` (his (1.3.2)),
with `b₀_n` those of `Σ_q a(q)^{-s}`. Then `Σ_{kl = n} z_k e_l` are the coefficients of his series
`φ`: the square of `Σ_q (a(q)^{-s} ζ(2s) + Σ_{(m, m') ∈ ℤ × ℕ*} q(m, m')^{-s}) = ζ_K(s)` (his
(1.3.1)) less the terms `a(q)^{-s} a(q')^{-s} ζ(2s)²` with `a(q) a(q') < U`.

Source: J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, §3.4 (pp. 316–317). -/
theorem norm_convolution_tail_le_convolution_squared_sub_deleted (U : ℝ) {ψ g : ℕ → ℂ}
    {z b b₀ : ℕ → ℝ} (hb₀ : ∀ n ≠ 0, 0 ≤ b₀ n) (hb₀b : ∀ n ≠ 0, b₀ n ≤ b n)
    (hψ : ∀ n ≠ 0, ‖ψ n‖ ≤ z n) (hg : ∀ n ≠ 0, ‖g n‖ ≤ (b ⍟ b) n) (n : ℕ) :
    ‖(ψ ⍟ fun m => if m ∈ Nat.smoothNumbers ⌈U⌉₊ then 0 else g m) n‖ ≤
      (z ⍟ fun m => (b ⍟ b) m - if (m : ℝ) < U then (b₀ ⍟ b₀) m else 0) n := by
  -- `e_m ≥ 0` and `‖g*_m‖ ≤ e_m` for every `m ≠ 0`.
  have hb : ∀ m ≠ 0, 0 ≤ b m := fun m hm => (hb₀ m hm).trans (hb₀b m hm)
  have hmem : ∀ {m : ℕ} (x : ℕ × ℕ), x ∈ m.divisorsAntidiagonal → x.1 ≠ 0 ∧ x.2 ≠ 0 :=
    fun x hx => Nat.ne_zero_of_mem_divisorsAntidiagonal hx
  have hbb : ∀ m, 0 ≤ (b ⍟ b) m := fun m => by
    rw [LSeries.convolution_def]
    exact Finset.sum_nonneg fun x hx => mul_nonneg (hb _ (hmem x hx).1) (hb _ (hmem x hx).2)
  have he0 : ∀ m, 0 ≤ (b ⍟ b) m - if (m : ℝ) < U then (b₀ ⍟ b₀) m else 0 := by
    intro m
    split_ifs
    · rw [sub_nonneg, LSeries.convolution_def, LSeries.convolution_def]
      exact Finset.sum_le_sum fun x hx =>
        mul_le_mul (hb₀b _ (hmem x hx).1) (hb₀b _ (hmem x hx).2) (hb₀ _ (hmem x hx).2)
          (hb _ (hmem x hx).1)
    · rw [sub_zero]; exact hbb m
  have hge : ∀ m : ℕ, m ≠ 0 → ‖(if m ∈ Nat.smoothNumbers ⌈U⌉₊ then 0 else g m)‖ ≤
      (b ⍟ b) m - if (m : ℝ) < U then (b₀ ⍟ b₀) m else 0 := by
    intro m hm
    by_cases hs : m ∈ Nat.smoothNumbers ⌈U⌉₊
    · rw [ite_eq_left_iff.2 (fun h => absurd hs h), norm_zero]; exact he0 m
    · have hU : ¬ (m : ℝ) < U :=
        not_lt.2 (Nat.ceil_le.1 (Nat.smoothNumbers_compl ⌈U⌉₊ ⟨hs, hm⟩))
      rw [ite_eq_right_iff.2 (fun h => absurd h hs), ite_eq_right_iff.2 (fun h => absurd h hU),
        sub_zero]
      exact hg m hm
  rw [LSeries.convolution_def, LSeries.convolution_def]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x hx => ?_)
  rw [norm_mul]
  exact mul_le_mul (hψ _ (hmem x hx).1) (hge _ (hmem x hx).2) (norm_nonneg _)
    ((norm_nonneg _).trans (hψ _ (hmem x hx).1))

end MetaMathlibExt
