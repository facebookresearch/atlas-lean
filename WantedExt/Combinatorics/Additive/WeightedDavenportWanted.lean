/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Order.Lattice.Nat
public import MathlibExt.Combinatorics.Additive.WeightedDavenportInterval
public import MathlibExt.Combinatorics.Additive.WeightedDavenportInitialInterval
public import MathlibExt.Combinatorics.Additive.WeightedDavenportPrimePow
public import MathlibExt.Combinatorics.Additive.WeightedDavenportZModProdSelf
public import MathlibExt.Combinatorics.Additive.WeightedDavenportNondivisibleProduct
public import MathlibExt.Combinatorics.Additive.WeightedDavenportDivisibleProduct
public import Mathlib.NumberTheory.Padics.PadicVal.Defs
public import MathlibExt.Combinatorics.Additive.WeightedDavenportPrimePowConst
public import MathlibExt.Combinatorics.Additive.WeightedDavenportPrimeAvoiding
public import MathlibExt.Combinatorics.Additive.WeightedDavenportHalfInterval

namespace MetaMathlibExt

@[expose] public section



/-- **Olson's theorem for abelian $p$-groups.** Let $p$ be a prime, $r \ge 0$ and let
$e_1, \dots, e_r \ge 1$ be natural numbers. The Davenport constant $D(G) = D_{\{1\}}(G)$ of
$G = \mathbb{Z}/p^{e_1}\mathbb{Z} \oplus \dots \oplus \mathbb{Z}/p^{e_r}\mathbb{Z}$ is
$D(G) = 1 + \sum_{i=1}^{r} (p^{e_i} - 1)$. For $r = 0$ the group $G$ is trivial and this reads
$D(G) = 1$.

Source: Md Ibrahim Molla, *New Families of Weight Sets Yielding Prescribed Weighted Zero-Sum
Constants*, INTEGERS 26 (2026), Article A89, Theorem 4 (`integers-2026-A89-thm-4`). -/
public theorem_wanted weightedDavenport_one_pi_zmod_prime_pow (p r : ℕ) (hp : p.Prime)
    (e : Fin r → ℕ) (he : ∀ i, 1 ≤ e i) :
    weightedDavenport {1} ((i : Fin r) → ZMod (p ^ e i)) =
      ((1 + ∑ i, (p ^ e i - 1) : ℕ) : ℕ∞)

end

end MetaMathlibExt
