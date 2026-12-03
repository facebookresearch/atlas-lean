/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Enumerative.DegenerateHarmonicRiordan
public import MathlibExt.Combinatorics.Enumerative.DegenerateHarmonicStirlingTransform
public import MathlibExt.Combinatorics.Enumerative.DegenerateHarmonicRankStirlingFirst

namespace MetaMathlibExt

@[expose] public section

/-- **Degenerate Bernoulli and Euler sums of higher-rank degenerate harmonic numbers.** Let
$\lambda > 0$ and $\alpha > 0$ be real and let $n \ge 1$ be an integer. Write $\beta_{k,\lambda}$
and $\varepsilon_{k,\lambda}$ for the degenerate Bernoulli and Euler numbers,
$H_{m,\lambda}(\alpha)$ for the generalized degenerate harmonic numbers, and
$H_\lambda(m, r, \alpha)$ for the generalized degenerate harmonic numbers of rank $r$. Then
$\sum_{k=1}^{n} (-1)^k \beta_{k,\lambda} H_\lambda(n, k - 1, \alpha) / k! =
\alpha H_{n+1,\lambda}(\alpha) - 1$, and if moreover $\alpha \ne 1/2$, then
$\sum_{k=1}^{n} (-1)^{k+1} \varepsilon_{k,\lambda} H_\lambda(n, k - 1, \alpha) / k! =
((2\alpha)^{-n} - 1) / (2\alpha - 1)$.

Source: Ömer Duran, Neşe Ömür and Sibel Koparal, *Generalized Degenerate Harmonic Numbers and
Their Applications with Riordan Arrays*, INTEGERS 24 (2024), Article A41, Theorem 8
(`integers-2024-A41-thm-8`). -/
public theorem_wanted degenerateHarmonicRank_bernoulli_euler_sums {lam α : ℝ} (hlam : 0 < lam)
    (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n,
        (-1 : ℝ) ^ k * degenerateBernoulli lam k * degenerateHarmonicRank lam α n (k - 1) /
          k.factorial =
      α * generalizedDegenerateHarmonic lam α (n + 1) - 1 ∧
    (α ≠ 1 / 2 →
      ∑ k ∈ Finset.Icc 1 n,
          (-1 : ℝ) ^ (k + 1) * degenerateEuler lam k / k.factorial *
            degenerateHarmonicRank lam α n (k - 1) =
        (((2 * α) ^ n)⁻¹ - 1) / (2 * α - 1))

end

end MetaMathlibExt
