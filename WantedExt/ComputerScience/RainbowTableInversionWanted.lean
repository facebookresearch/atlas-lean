/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Fintype.Basic
public import MathlibExt.ComputerScience.RainbowTableInversion

/-!
# Hellman and rainbow tables

Time-memory trade-off inversion of a function `f : X → X` on a finite type `X`
(with `N = Fintype.card X`): precompute `m` chains of length `t` and store only
their endpoints, then invert `y` by rebuilding suffix chains from each column and
regenerating matching chains (M. E. Hellman, "A Cryptanalytic Time-Memory
Trade-Off", IEEE Transactions on Information Theory 26(4), 1980; P. Oechslin,
"Making a Faster Cryptanalytic Time-Memory Trade-Off", Advances in Cryptology
(CRYPTO 2003), LNCS 2729, 2003; D. Boneh and V. Shoup, "A Graduate Course in
Applied Cryptography", version 0.6, 2023, Section 18.7).

* `rainbowSuffix`: the online suffix chain rebuilt from column `j`.

The definitions `rainbowChain`, `rainbowChainCounted`, `rainbowEndpoint`,
`rainbowTableList`, `rainbowSuffixCounted`, `rainbowRegenCounted`, `rainbowCovered`,
`RainbowSearchResult`, `rainbowSearch` and `rainbowPrecomputeEvals` are defined in
`MathlibExt.ComputerScience.RainbowTableInversion`, and `rainbowTableInversion` is proved
there.

A Hellman table is the case of a single reduction function per table (`R` constant).
During precomputation a chain whose endpoint duplicates a stored one is discarded, which
is the `Function.Injective` hypothesis on the stored endpoints.
-/

@[expose] public section

namespace Cslib.Crypto.RainbowTable

/-- The online suffix chain rebuilt from column `j`: `R j y` followed by the remaining
steps. -/
def rainbowSuffix {X : Type*} (f : X → X) (R : ℕ → X → X) (y : X) (j : ℕ) : ℕ → X
  | 0 => R j y
  | k + 1 => R (j + k + 1) (f (rainbowSuffix f R y j k))

end Cslib.Crypto.RainbowTable

end
