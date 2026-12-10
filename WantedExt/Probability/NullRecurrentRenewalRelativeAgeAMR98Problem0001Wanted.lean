/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Relative age in null recurrent renewal processes (Thorisson, Problem 1.1)

H. Thorisson, Some Open Probability Problems, Problem 1.1: let `S_n = S_0 + X_1 + ⋯ + X_n` be a
renewal process with i.i.d. strictly positive non-lattice recurrence times of infinite mean (null
recurrent), `A_t` the age, `B_t` the residual life, `D_t = A_t + B_t` and `U_t = A_t / D_t`. Does
`U_t` still tend in distribution to a uniform random variable on `[0, 1]` as `t → ∞` (as it does in
the positive recurrent case)?
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.IdentDistrib
public import MathlibExt.Probability.NullRecurrentRenewalRelativeAgeAMR98Problem0001

@[expose] public section

namespace MathlibExt.Probability.NullRecurrentRenewalRelativeAgeAMR98Problem0001Wanted

/-!
Source: H. Thorisson, Some Open Probability Problems, Problem 1.1. UnsolvedMath record UM-09900001
(`AMR-098-0001`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

The claim refuted is the universal one, for zero-delay processes (`S_0 = 0`), a special case of
Thorisson's setting, so its failure answers the question. `X 0, X 1, …` are i.i.d. (Mathlib
`iIndepFun` plus `IdentDistrib`), strictly positive, non-lattice (`P(X ∈ dℤ) < 1` for every `d > 0`,
Thorisson's definition) with `E X = ∞`. With `S n = X 0 + ⋯ + X (n - 1)`, the event `{U_t ≤ u}` is
that `t` lies in a cycle `[S n, S (n + 1))` (of length `X n = D_t`) with `t - S n = A_t ≤ u X n`.
Convergence in distribution to the uniform law is `P(U_t ≤ u) → u` for every `u ∈ [0, 1]` (the
uniform distribution function is continuous).
-/

end MathlibExt.Probability.NullRecurrentRenewalRelativeAgeAMR98Problem0001Wanted
