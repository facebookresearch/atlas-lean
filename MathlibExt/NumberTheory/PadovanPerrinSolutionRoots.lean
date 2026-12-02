/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PadovanPerrinRhoRoots
public import MathlibExt.NumberTheory.PadovanPerrinRhoConvolution
public import MathlibExt.NumberTheory.GeneralizedPadovanPerrinModel

/-!
# Root expansion for generalized Padovan–Perrin solutions

Substituting the root moments into the finite rho expansion gives the original analytic formula.
The proven root formula on the initial zero window is needed because n-m can be below s+p.
Source: Spreafico, Rachidi and Catarino, INTEGERS24 (2024), ArticleA49, Proposition6.
-/

@[expose] public section

namespace MetaMathlibExt

open Polynomial

/-- **Analytic expression of the Padovan–Perrin sequences.** Let $k_1, k_2, p, s$ be natural
numbers with $k_1 > 0$, $p \ge 2$, $p < s$ and $k_1^2 < k_2$, let
$P(z) = z^{s+p} - k_1 z^p - k_2$, and let $v \colon \mathbb{N} \to \mathbb{C}$ satisfy
$v(n + s + p) = k_1 v(n + p) + k_2 v(n)$ for every $n$. For $0 \le m \le s + p - 1$ put
$A_m = k_2 v(m) + k_1 v(m + p)$ if $m < s$ and $A_m = k_2 v(m)$ if $m \ge s$. Then for every
$n \ge s + p$,
$$v(n) = \sum_{m=0}^{s+p-1} A_m \sum_{\lambda} \frac{\lambda^{n-1-m}}{P'(\lambda)},$$
where $\lambda$ runs over the complex roots of $P$ counted with multiplicity.

The paper assumes that the roots of $P$ are distinct; this follows from the other hypotheses
(Lemma 4 of the paper).

Source: Elen Viviani Pereira Spreafico, Mustapha Rachidi, and Paula Maria Machado Cruz Catarino,
*On a Model of (k;p;s)-Generalized Padovan-Perrin and Fibonacci Fundamental System*, INTEGERS 24
(2024), Article A49, Proposition 6 (`integers-2024-A49-prop-6`). -/
theorem padovanPerrin_eq_sum_roots (k₁ k₂ p s : ℕ) (hk₁ : 0 < k₁) (hp : 2 ≤ p)
    (hps : p < s) (hk : k₁ ^ 2 < k₂) (v : ℕ → ℂ)
    (hv : (padovanPerrinRecurrence (k₁ : ℂ) (k₂ : ℂ) p s).IsSolution v) (n : ℕ)
    (hn : s + p ≤ n) :
    v n = ∑ m ∈ Finset.range (s + p),
      ((k₂ : ℂ) * v m + if m < s then (k₁ : ℂ) * v (m + p) else 0) *
        ((X ^ (s + p) - C (k₁ : ℂ) * X ^ p - C (k₂ : ℂ)).roots.map fun x =>
          x ^ (n - 1 - m) /
            (derivative (X ^ (s + p) - C (k₁ : ℂ) * X ^ p - C (k₂ : ℂ))).eval x).sum := by
  have hsep := padovanPerrin_charPoly_separable k₁ k₂ p s hk₁ hp hps hk
  have hk₂ : (k₂ : ℂ) ≠ 0 := by
    exact_mod_cast (show k₂ ≠ 0 by omega)
  rw [padovanPerrin_eq_sum_rho (k₁ : ℂ) (k₂ : ℂ) p s (by omega) (by omega) v hv n hn]
  apply Finset.sum_congr rfl
  intro m hm
  have hm' : m < s + p := Finset.mem_range.mp hm
  rw [padovanPerrinRho_eq_sum_roots_of_pos (k₁ : ℂ) (k₂ : ℂ) p s (by omega) (by omega)
    hk₂ hsep (n - m) (by omega)]
  rw [show n - m - 1 = n - 1 - m by omega]
  ring

end MetaMathlibExt
