/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.EReal.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Order.LiminfLimsup

@[expose] public section

namespace MetaMathlibExt

/--
**Nesterenko's linear-independence criterion.** Let $s \ge 1$, let
$\theta_1, \ldots, \theta_s \in \mathbb{R}$, and let $0 < \alpha < 1 < \beta$.
Suppose that integer linear forms $\ell_n(X) = \sum_{j=1}^s p_{j,n} X_j$, for $n \ge 1$,
satisfy $\limsup_{n \to \infty} |p_{j,n}|^{1/n} \le \beta$ for every $j$ and
$\lim_{n \to \infty} |\ell_n(\theta)|^{1/n} = \alpha$. Then
$$1 - \frac{\log \alpha}{\log \beta} \le
\dim_{\mathbb{Q}} \operatorname{span}_{\mathbb{Q}}\{\theta_1, \ldots, \theta_s\}.$$

The family is indexed by `Fin s`; `p n j` is the coefficient of `θ j` in
$\ell_{n+1}$, so the root exponent is $1/(n+1)$ for $n \in \mathbb{N}$.
The coefficient limsup is taken in the extended real numbers, including infinite
limits. The evaluated-form limit is an exact real limit, and `Real.log` is the
natural logarithm.

Sources: Yu. V. Nesterenko, "On the linear independence of numbers",
Vestnik Moskovskogo Universiteta, Seriya I, Matematika, Mekhanika (1985), no. 1,
pp. 46–49; Moscow University Mathematics Bulletin 40 (1985), no. 1, pp. 69–74.
K. Ball and T. Rivoal, "Irrationalité d'une infinité de valeurs de la fonction zêta
aux entiers impairs", Inventiones Mathematicae 146 (2001), pp. 193–207, Proposition 1,
https://doi.org/10.1007/s002220100168.
S. Fischler, "Irrationalité de valeurs de zêta (d'après Apéry, Rivoal, …)",
Séminaire Bourbaki 910 (2002–2003), Astérisque 294 (2004), pp. 27–62, Théorème 6,
https://arxiv.org/abs/math/0303066v1.
-/
public theorem_wanted nesterenko_linear_independence_criterion
    (s : ℕ) (hs : 1 ≤ s) (θ : Fin s → ℝ) (α β : ℝ)
    (hα_pos : 0 < α) (hα_lt_one : α < 1) (hβ : 1 < β)
    (p : ℕ → Fin s → ℤ)
    (hp : ∀ j : Fin s,
      Filter.limsup (fun n : ℕ =>
        ((|(p n j : ℝ)| ^ (1 / ((n : ℝ) + 1)) : ℝ) : EReal)) Filter.atTop ≤
          (β : EReal))
    (hℓ : Filter.Tendsto (fun n : ℕ =>
      |∑ j : Fin s, (p n j : ℝ) * θ j| ^ (1 / ((n : ℝ) + 1)))
        Filter.atTop (nhds α)) :
    1 - Real.log α / Real.log β ≤
      (Module.finrank ℚ (Submodule.span ℚ (Set.range θ)) : ℝ)

end MetaMathlibExt
