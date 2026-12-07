/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Nat.Choose.Basic
public import MathlibExt.Combinatorics.Enumerative.WeightedSchreier
public import MathlibExt.Combinatorics.Enumerative.WeightedSchreierSmallOffset
public import MathlibExt.Combinatorics.Enumerative.WeightedSchreierSplit

/-!
# Weighted Schreier-type sets and the Fibonacci sequence

Statements from Hùng Việt Chu and Zachary Louis Vasseur, *Weighted Schreier-type Sets and the
Fibonacci Sequence*, The Fibonacci Quarterly 62 (2024), no. 4.

For `k ∈ ℕ` and a finite set `E` of positive integers, `ω_k(E)` counts the elements of `E`
other than `k`, and `a_{k,n}` counts the sets `E ⊆ {1, …, n}` that are empty or satisfy
`ω_k(E) < min E`. The condition `ω_k(E) < min E` is encoded as `ω_k(E) < m` for every `m ∈ E`,
which is vacuous for `E = ∅`. The definitions and the iterated partial sums of Section 3 are
taken from the arXiv version (arXiv:2405.19352v1), whose Section 3 numbering is shifted
against the journal labels used below: journal Proposition 3.1 is arXiv Proposition 3.2,
journal Lemmas 3.2-3.4 are arXiv Lemmas 3.3-3.5, and journal Proposition 3.5 is arXiv
Proposition 3.1.
-/
