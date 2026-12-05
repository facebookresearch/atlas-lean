/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Enumerative.KBoxLongAscentMoments
public import MathlibExt.Combinatorics.Enumerative.KBoxLongAscentVariance
public import MathlibExt.Combinatorics.Enumerative.KBoxReturnGF
public import MathlibExt.Combinatorics.Enumerative.KBoxPathsReturnsMeanVariance

/-!
# `k`-box paths: a subfamily of skew Dyck paths related to `k`-ary trees

Statements from Zhang and Zhuang, *A Subfamily of Skew Dyck Paths Related to
`k`-ary Trees*, Journal of Integer Sequences 27 (2024), Article 24.2.4
(arXiv:2306.15778). Skew Dyck paths are words over `{U, D, L}` that avoid the
factors `UL` and `LU`, have as many `U`s as `D`s and `L`s together, and have no
prefix with more `D`s and `L`s than `U`s; the semilength is the number of `U`s.
A `k`-box path of size `n` (`k ≥ 1`) is a skew Dyck path of semilength
`(k+2)n - 1` with exactly `n` factors `U D^k L`. A `k`-Dyck path is a word over
`Bool` (`true` for `U = (1,1)`, `false` for `D^{(k)} = (k,-k)`), and an
augmented `k`-Dyck path replaces each `D^{(k)}` by `U D^{k-1} L D`.
-/

namespace MetaMathlibExt

@[expose] public section

open SkewDyckStep

/-- The variable `x` of the bivariate generating functions. -/
local notation "𝒙" => (PowerSeries.X : PowerSeries (Polynomial ℤ))
/-- The variable `t` of the bivariate generating functions, a constant in `ℤ[t]`. -/
local notation "𝒕" => PowerSeries.C (Polynomial.X : Polynomial ℤ)

/-- **Number of $k$-box paths with $j$ long ascents.** Let $k \ge 1$, $n \ge 1$ and $j \ge 1$,
and let $a_{k,n,j}$ be the number of $k$-box paths of size $n$ with exactly $j$ long ascents.
Then
$$
j \, a_{k,n,j} = \binom{(k+1)n - 2}{j - 1} \binom{n - 1}{j - 1}.
$$
For $j > n$ both sides vanish.

Source: Zhang and Zhuang, *A Subfamily of Skew Dyck Paths Related to `k`-ary
Trees*, Journal of Integer Sequences 27 (2024), Article 24.2.4, Theorem 13
(`jis-2024-24.2.4-thm-13`). -/
public theorem_wanted card_kBoxPaths_longAscents {k n j : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hj : 1 ≤ j) :
    j * ((kBoxPaths k n).filter fun w => skewLongAscents w = j).card =
      ((k + 1) * n - 2).choose (j - 1) * (n - 1).choose (j - 1)

end

end MetaMathlibExt
