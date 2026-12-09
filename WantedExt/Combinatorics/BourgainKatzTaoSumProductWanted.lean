/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace MathlibExt.Combinatorics.BourgainKatzTaoSumProductWanted

open scoped Pointwise

/-- **Bourgain–Katz–Tao sum-product theorem over prime fields.** For every real
$\delta \in (0, 1/2)$ there exist reals $\varepsilon = \varepsilon(\delta) > 0$ and
$c = c(\delta) > 0$ such that for every prime $p$ and every finite set
$A \subseteq \mathbb{F}_p$ with $p^\delta \le |A| \le p^{1 - \delta}$, the sumset
$A + A$ and product set $A \cdot A$ in $\mathbb{F}_p$ satisfy
$\max(|A + A|, |A \cdot A|) \ge c |A|^{1 + \varepsilon}$.

Here $\mathbb{F}_p$ is `ZMod p`, finiteness is `Finset`, and the real powers are
`Real.rpow` (written `^`). The size hypotheses force $A$ to be nonempty, so no separate
nonemptiness hypothesis is needed.

Source: J. Bourgain, N. Katz, and T. Tao, *A sum-product estimate in finite fields, and
applications*, Geom. Funct. Anal. 14(1) (2004), 27–57, Theorem 4.3,
https://doi.org/10.1007/s00039-004-0451-1; T. Tao and V. H. Vu, *Additive Combinatorics*,
Cambridge University Press (2006), §2.8, https://doi.org/10.1017/cbo9780511755149. -/
public theorem_wanted bourgain_katz_tao_sum_product (δ : ℝ) (hδ_pos : 0 < δ)
    (hδ_lt : δ < 1 / 2) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ c : ℝ, 0 < c ∧ ∀ p : ℕ, p.Prime →
      ∀ A : Finset (ZMod p), (p : ℝ) ^ δ ≤ A.card →
        (A.card : ℝ) ≤ (p : ℝ) ^ (1 - δ) →
        c * (A.card : ℝ) ^ (1 + ε) ≤ max (A + A).card (A * A).card

end MathlibExt.Combinatorics.BourgainKatzTaoSumProductWanted
