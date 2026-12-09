/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# On Schreier-type sets, partitions, and compositions

Statements from Kevin Beanland and Hùng Việt Chu, "On
Schreier-Type Sets, Partitions, and Compositions", *Journal of
Integer Sequences* 27 (2024), Article 24.4.4
(<https://cs.uwaterloo.ca/journals/JIS/VOL27/Beanland/bean4.html>).
The publisher TeX at
<https://cs.uwaterloo.ca/journals/JIS/VOL27/Beanland/bean4.tex>
is the source used for the definitions below.

A finite set `A` of positive integers is *Schreier* if it is empty
or `min A ≥ |A|`, and *`ℓ`-strong Schreier* if it is empty or
`min A ≥ ℓ|A| - ℓ + 1`; both are encoded here by the equivalent
conditions on all elements of `A`, which are vacuous for `A = ∅`.
A set is *sparse* if the differences between consecutive elements
(in increasing order) are non-decreasing, and *strongly sparse*
if they are strictly increasing; both are encoded by quantifying
over consecutive triples, which is vacuous for `|A| ≤ 2`, as in
the paper.

Partitions are Mathlib's `Nat.Partition`, with `P.parts` the
multiset of parts.  The paper's conventions `|E_{0,ℓ}| = 1` etc.
are automatic since `Nat.Partition 0` has the single empty
partition.  Compositions are Mathlib's `Composition u`, with
parts at least `v` imposed on `c.blocks` and exactly `s` parts
as `c.length = s`.

Parameter ranges follow the paper (whose `ℕ` is the positive
integers): Theorem 6 allows `ℓ ≥ 0` explicitly, Theorem 9 allows
`ℓ ≥ 0` but quantifies `m, n ∈ ℕ` (so `1 ≤ m` is a hypothesis
below), and the Section 4 setup chooses `n ≥ 1` and `ℓ ≥ 0`, so
`ℓ = 0` in Theorems 6 and 9 and in Lemma 11/Corollaries 12-13
is paper domain, not an extension.  Theorem 7 is quantified over
`1 ≤ n` and `1 ≤ ℓ`: the paper quantifies over `n, ℓ ∈ ℕ`, and
the identities fail at `ℓ = 0` (for example
`|A_{2,0}| = 2 ≠ 1 = |G_{1,0}|`).  Partition counts are defined
through Mathlib's `Nat.Partition.restricted` and
`Nat.Partition.distincts`; set-family counts are filtered
powersets; composition counts use Mathlib's `Composition u`
(positive block sizes), which agrees with the paper's `c(u, v)`
and `c(u, v, s)` at the values `v = ℓ + 1 ≥ 1` used in
Theorem 9.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.SetTheory.Cardinal.Finite
public import MathlibExt.Combinatorics.Enumerative.RefinedSchreierMinimum
public import MathlibExt.Combinatorics.Enumerative.SchreierSparseCount
public import MathlibExt.Combinatorics.Enumerative.SchreierStrongSparsePartitionCount
public import MathlibExt.Combinatorics.Enumerative.StrongSchreierCount
