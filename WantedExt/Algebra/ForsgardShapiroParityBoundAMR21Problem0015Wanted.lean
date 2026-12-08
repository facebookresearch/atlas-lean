/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Forsgård–Shapiro's parity bound on real zeros (Shapiro, Conjecture 10)

B. Shapiro, Problems around polynomials, Conjecture 10 (J. Forsgård, B. Shapiro): let `f(z) =
∑_{k=0}^{n} a_k z^k` have positive coefficients, put `c_k = a_k² - a_{k-1} a_{k+1}` (`a_{-1} =
a_{n+1} = 0`), let `0 = k_1 < k_2 < ⋯ < k_m = n` be the indices with `c_{k_i}` non-negative and
`v(f)` the number of changes in the sequence `k_i mod 2`. Then the number of real zeros of `f` does
not exceed `v(f)`.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Real.Basic
public import MathlibExt.Algebra.ForsgardShapiroParityBound

@[expose] public section

namespace MathlibExt.Algebra.ForsgardShapiroParityBoundAMR21Problem0015Wanted

/-!
Source: B. Shapiro, Problems around polynomials: the good, the bad and the ugly..., Arnold Math. J.
1 (2015), arXiv:1503.05295, Conjecture 10 (J. Forsgård, B. Shapiro). UnsolvedMath record UM-02200015
(`AMR-021-0015`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Real zeros are counted with multiplicity (`f.roots`, the multiset of real roots), as in
Katkova–Shapiro–Vishnyakova (Shapiro is a coauthor), whose counterexample has a 13-fold real zero;
with distinct zeros it would have only one. Positive coefficients means `a_0, …, a_n > 0` for `n =
deg f`. `c_k` uses `Polynomial.coeff`, which vanishes above the degree, and `a_{-1} = 0`;
`nonnegDifferenceIndices f` lists the `k ≤ n` with `c_k ≥ 0` in increasing order (it starts at `0`
and ends at `n`, since `c_0 = a_0²` and `c_n = a_n²`), and `v(f)` counts its consecutive pairs of
different parity.
-/

open Polynomial

end MathlibExt.Algebra.ForsgardShapiroParityBoundAMR21Problem0015Wanted
