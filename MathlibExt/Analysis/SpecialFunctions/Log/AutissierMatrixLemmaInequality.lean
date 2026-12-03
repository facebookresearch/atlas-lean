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

/-!
# The real inequality behind Autissier's simplified matrix lemma

P. Autissier, *Un lemme matriciel effectif*, deduces his Corollaire 1.4 from his Théorème 1.1 by
bounding each term of the sum of Théorème 1.1 from below:

* `Autissier.matrixLemma_inequality`: for an integer $g \ge 1$ and real numbers
  $\varepsilon \in \mathopen]0, 1\mathclose[$ and $\rho > 0$, with
  $\rho' = \min(\rho, \sqrt{\pi/(3g)})$ and $\kappa = \sqrt{3/(2\pi^3 e)}$,
  $\frac{\pi}{6 \rho'^2} + g \log(\kappa \rho' \sqrt g) \ge
  \frac{(1 - \varepsilon)\pi}{6 \rho^2} - \frac{g}{2} \log \frac{2\pi^2}{\varepsilon}$.
-/

@[expose] public section

open Real

namespace Autissier

/-- **The real inequality behind the simplified matrix lemma.** Let $g \ge 1$ be an integer,
$\varepsilon \in \mathopen]0, 1\mathclose[$ and $\rho > 0$ real numbers, and put

$$\rho' = \min\Bigl(\rho, \sqrt{\frac{\pi}{3g}}\Bigr), \qquad
\kappa = \sqrt{\frac{3}{2 \pi^3 e}}.$$

Then

$$\frac{\pi}{6 \rho'^2} + g \log\bigl(\kappa\, \rho' \sqrt{g}\bigr) \ge
\frac{(1 - \varepsilon) \pi}{6 \rho^2} - \frac{g}{2} \log \frac{2 \pi^2}{\varepsilon}.$$

The left side is the term of Autissier's Théorème 1.1 for an embedding $\sigma$ with
$\rho = \rho(A_\sigma, L_\sigma)$ and $\rho' = \rho_\sigma$; summing over the embeddings gives his
Corollaire 1.4. The proof writes $\log u \le u - 1$ for $u = \varepsilon \pi / (3 g \rho'^2)$,
which gives $\log(g \rho'^2) \ge \log \frac{\varepsilon \pi}{3} + 1 - u$, and uses
$\rho' \le \rho$.

Corollaire 1.4, applied with $\varepsilon = 1/8$, gives the bound of the end of the proof of
Gaudron and Rémond's Lemme 8.4 in *Polarisations et isogénies*, whose numerical constant
$\frac{6 \times 16^2}{(1 - \varepsilon)\pi} \bigl(136 + 68 \log \frac{2\pi^2}{\varepsilon}\bigr)$
is bounded by `GaudronRemond.eightPeriods_constant_le_exp`; the terms $(1 - \varepsilon)\pi$
and $\log(2 \pi^2 / \varepsilon)$ appear here in the same form.

Source: P. Autissier, *Un lemme matriciel effectif*, read in the version arXiv:1104.5644
(version 1), <https://arxiv.org/abs/1104.5644v1>: the constant $\kappa$ and Théorème 1.1, p. 1;
Corollaire 1.4 and its proof, p. 2 ("il suffit d'écrire $\ln u_\sigma \le u_\sigma - 1$"). -/
theorem matrixLemma_inequality (g : ℕ) (hg : 1 ≤ g) {ε ρ : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hρ : 0 < ρ) :
    (1 - ε) * π / (6 * ρ ^ 2) - (g : ℝ) / 2 * log (2 * π ^ 2 / ε) ≤
      π / (6 * min ρ √(π / (3 * g)) ^ 2) +
        g * log (√(3 / (2 * π ^ 3 * exp 1)) * min ρ √(π / (3 * g)) * √g) := by
  set r := min ρ √(π / (3 * g)) with hr
  have hg0 : (0 : ℝ) < g := by exact_mod_cast hg
  have hr0 : 0 < r := lt_min hρ (sqrt_pos.2 (by positivity))
  have hrρ : r ≤ ρ := min_le_left _ _
  set u := ε * π / (3 * g * r ^ 2) with hu
  have hu0 : 0 < u := by positivity
  -- `κ r √g = √(ε / (2π²) / (e u))`.
  have hX : √(3 / (2 * π ^ 3 * exp 1)) * r * √g = √(ε / (2 * π ^ 2) / (exp 1 * u)) := by
    have hid : ε / (2 * π ^ 2) / (exp 1 * u) = 3 / (2 * π ^ 3 * exp 1) * r ^ 2 * g := by
      rw [hu]
      field_simp
    rw [hid, sqrt_mul (show (0 : ℝ) ≤ 3 / (2 * π ^ 3 * exp 1) * r ^ 2 by positivity),
      sqrt_mul (show (0 : ℝ) ≤ 3 / (2 * π ^ 3 * exp 1) by positivity), sqrt_sq hr0.le]
  have hlogX : log (ε / (2 * π ^ 2) / (exp 1 * u)) = -log (2 * π ^ 2 / ε) - 1 - log u := by
    rw [log_div (by positivity) (by positivity), log_mul (exp_pos 1).ne' hu0.ne', log_exp,
      log_div hε₀.ne' (by positivity), log_div (by positivity) hε₀.ne']
    ring
  have hlogu : (g : ℝ) * log u ≤ g * (u - 1) :=
    mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hu0) hg0.le
  have hgu : (g : ℝ) * u = ε * π / (3 * r ^ 2) := by
    rw [hu]
    field_simp
  have hmono : (1 - ε) * π / (6 * ρ ^ 2) ≤ (1 - ε) * π / (6 * r ^ 2) := by
    have h1ε : 0 ≤ (1 - ε) * π := mul_nonneg (by linarith) pi_pos.le
    gcongr
  have hsplit : (1 - ε) * π / (6 * r ^ 2) = π / (6 * r ^ 2) - ε * π / (3 * r ^ 2) / 2 := by
    field_simp
    ring
  rw [hX, log_sqrt (by positivity), hlogX]
  nlinarith

end Autissier
