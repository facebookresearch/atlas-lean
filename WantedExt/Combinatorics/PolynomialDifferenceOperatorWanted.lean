/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Group.ForwardDiff
public import MathlibExt.Combinatorics.PolynomialDifferenceOperator

/-!
# Forward-difference expansion

The change-of-basis statement from powers of the forward shift to iterates of the forward
difference operator.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.PolynomialDifferenceOperator

/-- Let `K` be a field of characteristic zero and let $L = \sum_{i=0}^{d} p_i S^i$, with $S$ the
forward shift $(Su)(n) = u(n + 1)$, be an order-`d` operator on sequences `u : ℕ → K`. With the
forward difference $(\Delta u)(n) = u(n + 1) - u(n)$ and $q_j = \sum_{i=j}^d \binom{i}{j} p_i$,
the same action is $(Lu)(n) = \sum_{j=0}^d q_j(n)(\Delta^j u)(n)$.

Source: ATLAS, *Linear difference operator with polynomial coefficients*
(`af_dfada6e164e9ffa4e0f50272`), equivalent forward-difference expansion. The page credits
M. Petkovšek, *Hypergeometric solutions of linear recurrences with polynomial coefficients*,
J. Symbolic Comput. 14 (1992), https://doi.org/10.1016/0747-7171(92)90038-6, and Petkovšek,
Wilf, and Zeilberger, *A = B*, §8.1–§8.3, https://www2.math.upenn.edu/~wilf/AeqB.html, which
states the expansion for operators whose coefficients $p_d$ and $p_0$ are both nonzero; the
source does not state the case $p_0 = 0$. -/
public theorem_wanted apply_eq_sum_iterate_forwardDifference {K : Type*} [Field K] [CharZero K]
    {d : ℕ} (L : PolynomialDifferenceOperator K d) (u : ℕ → K) (n : ℕ) :
    L.apply u n = ∑ j : Fin (d + 1),
      (L.differenceCoeff j).eval (n : K) * (((fwdDiff 1)^[j.val]) u) n

end MathlibExt.Combinatorics.PolynomialDifferenceOperator
