/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Enumerative.Partition.MercaDistinctPartsSum
public import MathlibExt.Combinatorics.Enumerative.Partition.MercaSignedTriangularSum
public import MathlibExt.Combinatorics.Enumerative.Partition.MercaSquareSum
public import MathlibExt.Combinatorics.Enumerative.Partition.MercaTwiceSquareSum
public import MathlibExt.Combinatorics.Enumerative.Partition.MercaDistinctPartsSumSumDistinctPartsModEqTriangularEqNonnegCrank
public import MathlibExt.Combinatorics.Enumerative.Partition.MercaDistinctPartsSumSumDistinctPartsMultAtLeastTriangularEqNonnegCrank
public import MathlibExt.Combinatorics.Enumerative.Partition.MercaDistinctPartsSumSumDistinctPartsMultAtLeastPentagonalEqNonnegRank
public import MathlibExt.Combinatorics.Enumerative.Partition.MercaDistinctPartsSumSumDistinctPartsMultAtLeastPentagonalEqPosRank

/-!
# Merca's identities for sums of different parts (statements)

Statement-only targets from Cristina Ballantine, *Combinatorial Proofs of Merca's Identities
Involving the Sum of Different Parts Congruent to r Modulo m in All Partitions of n*,
INTEGERS 24 (2024), Article A15. The identity `sumDistinctPartsModEq_triangular_eq_nonnegCrank`
is proved in
`MathlibExt.Combinatorics.Enumerative.Partition.MercaDistinctPartsSumSumDistinctPartsModEqTriangularEqNonnegCrank`.
The identity `sumDistinctPartsMultAtLeast_triangular_eq_nonnegCrank` is proved in
`MathlibExt.Combinatorics.Enumerative.Partition.MercaDistinctPartsSumSumDistinctPartsMultAtLeastTriangularEqNonnegCrank`.
The identity `sumDistinctPartsMultAtLeast_pentagonal_eq_nonnegRank` is proved in
`MathlibExt.Combinatorics.Enumerative.Partition.MercaDistinctPartsSumSumDistinctPartsMultAtLeastPentagonalEqNonnegRank`.
The identity `sumDistinctPartsMultAtLeast_pentagonal_eq_posRank` is proved in the module
`MercaDistinctPartsSumSumDistinctPartsMultAtLeastPentagonalEqPosRank` of
`MathlibExt.Combinatorics.Enumerative.Partition`.
`a_{r,m}(n)` is `sumDistinctPartsModEq m r n` and `s_m(n)` is
`sumDistinctPartsMultAtLeast m n`; `p(k)` is `Fintype.card (Nat.Partition k)`. The paper's
infinite sums (all terms vanish at negative arguments) become finite sums over the indices
whose shifted argument is nonnegative. `q_odd(k)` is `(Nat.Partition.oddDistincts k).card`,
`q(k/2)` (zero for odd `k`) is `(Nat.Partition.distincts (k / 2)).card` for even `k`, and
`p_{e-o}(k)` is `∑_{μ ⊢ k} (-1)^{ℓ(μ)}`.
-/

namespace MetaMathlibExt

@[expose] public section

end

end MetaMathlibExt
