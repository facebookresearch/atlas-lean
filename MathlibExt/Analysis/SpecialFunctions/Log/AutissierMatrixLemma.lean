/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.BigOperators.Field
import MathlibExt.Analysis.SpecialFunctions.Log.AutissierMatrixLemmaInequality

/-!
# Autissier's simplified matrix lemma from his Théorème 1.1

P. Autissier, *Un lemme matriciel effectif*, arXiv:1104.5644v1, deduces his Corollaire 1.4 from
his Théorème 1.1 by bounding each term of the mean from below. This module sums that bound over
the embeddings.

* `Autissier.matrixLemma_of_heightLowerBound`.
-/

@[expose] public section

open Real

namespace Autissier

-- The constant of Autissier's Théorème 1.1: with `κ = √(3 / (2π³e))`,
-- `g log(κ √g) = -(g/2) log(2π²) + (g/2) log(3g/(πe))`, the sum of the constant
-- `-(g/2) log(2π²)` of Bost's bound (Autissier's Théorème 3.1, p. 5) and the constant
-- `(g/2) log(3g/(πe))` of the lower bound for `2 I(A; L)` in the proof of Théorème 1.1
-- (§3.2, p. 6).
theorem natCast_mul_log_kappa_mul_sqrt (g : ℕ) (hg : 1 ≤ g) :
    (g : ℝ) * log (√(3 / (2 * π ^ 3 * exp 1)) * √g) =
      -((g : ℝ) / 2 * log (2 * π ^ 2)) + g / 2 * log (3 * g / (π * exp 1)) := by
  have hg0 : (0 : ℝ) < g := by exact_mod_cast hg
  -- `κ √g = √(3g / (2π³e))` and `3g / (2π³e) = (3g / (πe)) / (2π²)`.
  rw [← sqrt_mul (by positivity), log_sqrt (by positivity)]
  have hid : 3 / (2 * π ^ 3 * exp 1) * g = 3 * g / (π * exp 1) / (2 * π ^ 2) := by
    field_simp
  rw [hid, log_div (by positivity) (by positivity)]
  ring

/-- **Autissier's simplified matrix lemma from his Théorème 1.1** (real form). Let $g \ge 1$ be
an integer, $\varepsilon \in \mathopen]0, 1\mathclose[$, $(\rho_\sigma)_\sigma$ a finite nonempty
family of positive real numbers indexed by $n$ elements, $h$ a real number, and put
$\rho'_\sigma = \min(\rho_\sigma, \sqrt{\pi/(3g)})$ and $\kappa = \sqrt{3/(2\pi^3 e)}$. If

$$h \ge \frac{1}{n} \sum_\sigma \Bigl(\frac{\pi}{6 {\rho'_\sigma}^2} +
g \log\bigl(\kappa\, \rho'_\sigma \sqrt g\bigr)\Bigr),$$

then

$$h + \frac{g}{2} \log \frac{2 \pi^2}{\varepsilon} \ge
\frac{1}{n} \sum_\sigma \frac{(1 - \varepsilon) \pi}{6 \rho_\sigma^2}.$$

For a principally polarized abelian variety $(A, L)$ of dimension $g$ over a number field $K$,
with $n = [K : \mathbb{Q}]$, $\rho_\sigma = \rho(A_\sigma, L_\sigma)$ and $h = h_{Fa}(A)$, the
hypothesis is Autissier's Théorème 1.1 and the conclusion is his Corollaire 1.4.

The proof sums the bound of `Autissier.matrixLemma_inequality` over the embeddings. With
$\varepsilon = 1/8$, the constants $(1 - \varepsilon) \pi$ and
$\log(2 \pi^2 / \varepsilon)$ are those bounded in `GaudronRemond.eightPeriods_constant_le_exp`.

Source: P. Autissier, *Un lemme matriciel effectif*, read in the version arXiv:1104.5644
(version 1), <https://arxiv.org/abs/1104.5644v1>: the constant $\kappa$ and Théorème 1.1, p. 1;
Corollaire 1.4 and its proof, p. 2. -/
theorem matrixLemma_of_heightLowerBound {ι : Type*} [Fintype ι] [Nonempty ι] (g : ℕ)
    (hg : 1 ≤ g) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) (ρ : ι → ℝ) (hρ : ∀ σ, 0 < ρ σ) (h : ℝ)
    (hthm : (∑ σ, (π / (6 * min (ρ σ) √(π / (3 * g)) ^ 2) +
        g * log (√(3 / (2 * π ^ 3 * exp 1)) * min (ρ σ) √(π / (3 * g)) * √g))) /
        Fintype.card ι ≤ h) :
    (∑ σ, (1 - ε) * π / (6 * ρ σ ^ 2)) / Fintype.card ι ≤ h + g / 2 * log (2 * π ^ 2 / ε) := by
  set n : ℝ := (Fintype.card ι : ℝ) with hn_def
  have hn : 0 < n := by rw [hn_def]; exact_mod_cast Fintype.card_pos
  set c : ℝ := (g : ℝ) / 2 * log (2 * π ^ 2 / ε) with hc_def
  -- Sum the termwise bound over the embeddings.
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun σ _ ↦
    matrixLemma_inequality g hg hε₀ hε₁ (hρ σ)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hn_def,
    ← hc_def] at hsum
  have h1 : (∑ σ, (1 - ε) * π / (6 * ρ σ ^ 2)) / n - c ≤
      (∑ σ, (π / (6 * min (ρ σ) √(π / (3 * g)) ^ 2) +
        g * log (√(3 / (2 * π ^ 3 * exp 1)) * min (ρ σ) √(π / (3 * g)) * √g))) / n := by
    rw [div_sub' hn.ne', div_le_div_iff_of_pos_right hn]
    linarith
  linarith

end Autissier
