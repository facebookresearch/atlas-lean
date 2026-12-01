/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Tree.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Defs
public import MathlibExt.Analysis.SpecialFunctions.TakagiFunction
public import MathlibExt.NumberTheory.Digits.BinaryDigitSum
public import MathlibExt.NumberTheory.TakagiDNodeEvenSuccessor
public import MathlibExt.NumberTheory.TakagiDNodeOddSuccessor
public import MathlibExt.NumberTheory.TakagiDNodeSuccessor
public import MathlibExt.NumberTheory.TakagiDNodeLevelPred
public import MathlibExt.NumberTheory.TakagiDyadicDigitWeights
public import MathlibExt.NumberTheory.TakagiDNodeDigitWeight
public import MathlibExt.NumberTheory.TakagiDyadicHammingSum
public import MathlibExt.NumberTheory.TakagiTrollopeFormula
public import MathlibExt.NumberTheory.TakagiDNodeDyadicValue
public import MathlibExt.NumberTheory.TakagiDyadicIdentities
public import MathlibExt.NumberTheory.TakagiDyadicLevelSum
public import MathlibExt.NumberTheory.TakagiDyadicSlope
public import MathlibExt.NumberTheory.TakagiDNodeTreeCount
public import MathlibExt.NumberTheory.TakagiDyadicMidpoint

/-!
# Takagi function identities on dyadic rationals

Statements from Laura Monroe, *Takagi Function Identities on Dyadic Rationals*, Journal of
Integer Sequences 27 (2024), Article 24.2.7 (arXiv 2111.05996).

Conventions shared by all declarations below.

* The Takagi function `τ(r / 2^k)` is `takagiNewdef r (k - 1)`, the paper's own Definition
  `takagi_newdef` (already in `MathlibExt`), which evaluates `τ` at `n / 2^(k+1)`.
* Notation `not_n`: a positive integer is `n = 2^k + r` with `0 ≤ r < 2^k`, and `x = r / 2^k`.
* The binary digit `nᵢ` is `n / 2^i % 2`, the Hamming weight `s₁(n)` is
  `(Nat.digits 2 n).sum`, `⌊log₂ n⌋` is `Nat.log 2 n`, and the position `ρ₁` of the
  lowest nonzero bit of `r > 0` is `padicValNat 2 r`.
* `S₁(n) = ∑_{i<n} s₁(i)` is written out as a `Finset.range` sum.
-/

namespace MetaMathlibExt

@[expose] public section

open Finset

/-- **Symmetry of the D-node counts.** For all natural numbers $k$ and $r$ with $r \le 2^k$,
$\delta(2^{k+1} - r) = \delta(2^k + r)$, where $\delta(n)$ denotes the number of D-nodes in the
divide-and-conquer tree on $n$ leaves.

Source: Laura Monroe, *Takagi Function Identities on Dyadic Rationals*, Journal of Integer
Sequences 27 (2024), Article 24.2.7, Lemma 18 (`jis-2024-24.2.7-lem-18`). -/
public theorem_wanted dcDNodes_two_pow_succ_sub (k r : ℕ) (hr : r ≤ 2 ^ k) :
    dcDNodes (2 ^ (k + 1) - r) = dcDNodes (2 ^ k + r)

end

end MetaMathlibExt
