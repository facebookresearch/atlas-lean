/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.Data.Int.Interval
public import MathlibExt.Combinatorics.Enumerative.Partition.KTupleRegularPartitions
public import MathlibExt.Combinatorics.Enumerative.Partition.KTupleRegularPartitionPrimePower
public import MathlibExt.Combinatorics.Enumerative.TripartitionNinePrimePowers
public import MathlibExt.Combinatorics.Enumerative.Partition.NathSaikiaSarmaTripartitionCongruence
public import MathlibExt.Combinatorics.Enumerative.Partition.QEulerProductCongruence
public import MathlibExt.Combinatorics.Enumerative.Partition.SignedEulerProduct
public import MathlibExt.Combinatorics.Enumerative.Partition.GaussThetaEulerProduct
import Mathlib
public import MathlibExt.Combinatorics.Enumerative.KTupleRegularPartitionsTripleTwoModTwentyFour
public import MathlibExt.Combinatorics.Enumerative.KTupleRegularPartitionsTripleTwoPrimePowerModEightAndTwentyFour
public import MathlibExt.Combinatorics.Enumerative.KTupleRegularPartitionsQEulerProductTwoSquareIdentity

namespace MetaMathlibExt

@[expose] public section

/--
**A fifth-power Euler product identity.** Write $f_k = \prod_{i \ge 1} (1 - q^{ki})$ for the
Euler products, as integer power series in $q$. Then
$$f_1^5 = f_2^2 \sum_{m \in \mathbb{Z}} (6m + 1)\, q^{m(3m+1)/2}.$$
This is the identity $f_1^5 / f_2^2 = \sum_{m \in \mathbb{Z}} (6m + 1)\, q^{m(3m+1)/2}$ with the
denominator cleared. The coefficient of $q^n$ in the sum is computed over the integers $m$ with
$|m| \le n + 1$, which include every solution of $m(3m+1)/2 = n$.

Source: Bishnu Paudel, James A. Sellers, and Haiyang Wang, *Extending Recent Work of Nath, Saikia,
and Sarma on k-Tuple ℓ-Regular Partitions*, INTEGERS 26 (2026), Article A4, Lemma 3, equation
f15/f22.
-/
public theorem_wanted qEulerProduct_fifth_power_identity :
    qEulerProduct 1 ^ 5 = qEulerProduct 2 ^ 2 * boundedBilateralSeries
      (fun m => m * (3 * m + 1) / 2) (fun m => 6 * m + 1)

end

end MetaMathlibExt
