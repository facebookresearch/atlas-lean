/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Counting appearances of integers in sets of arithmetic progressions

Statements from Florian Pausinger, "Counting Appearances of
Integers in Sets of Arithmetic Progressions", *INTEGERS* 26
(2026), Article A50
(<https://math.colgate.edu/~integers/aa50/aa50.pdf>),
DOI `10.5281/zenodo.19949416`.

For primes `p : Fin k → ℕ` and a choice `r : Fin k → ℕ` of
residue classes, `γ(n) = #{i : n ≡ r i (mod p i)}` counts the
chosen residue classes containing `n`; `n ∈ [1, ∏ i, p i]` is
*free* if `γ(n) = 0`, *available* if `γ(n) ≤ 1`, and *occupied*
if `γ(n) > 1`.  The paper's sequences are determinants:
`A_k(p_1, …, p_k)` is the determinant of the `k × k` matrix of
ones with `p_1, …, p_k` on the diagonal, and `F_k` is `(-1)^k`
times the determinant of the `(k+1) × (k+1)` matrix obtained by
bordering it with a first row and last column of ones.  For the
first `k` primes these are the paper's `a_k` (OEIS A067549:
`2, 5, 22, 140, 1448, …`) and `f_k` (OEIS A005867:
`1, 2, 8, 48, 480, …`), with `Nat.nth Nat.Prime` zero-indexed.

Lemmas 3-4 compare the first `k + 1` primes with the first `k`;
the restriction of the residue choice is `r ∘ Fin.castSucc`, and
the last prime is `Nat.nth Nat.Prime k`.  Lemma 3's occupied
recurrence is written without subtraction:
`occ(k+1) + free(k) = P_k + (p_{k+1} - 1)·occ(k)`.

The definitions `onesDiagDet`, `residueHitCount` and
`availableCount`, together with the proved count of available
integers for two distinct primes, are in
`MathlibExt.NumberTheory.CountingAppearancesProgressions`.
The bordered matrix and its determinant, `freeCount`, and the proved
count of free integers for two distinct primes are in
`MathlibExt.NumberTheory.CountingAppearancesProgressionsFreeCount`, which this module imports.
Lemma 6, the count of available integers for three distinct primes
(`availableCount_three_primes`), is proved in
`MathlibExt.NumberTheory.CountingAppearancesProgressionsAvailableCountThreePrimes`, which this
module imports.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import MathlibExt.NumberTheory.CountingAppearancesProgressionsAvailableRecurrence
public import MathlibExt.NumberTheory.CountingAppearancesProgressionsAvailableFirstPrimes
public import MathlibExt.NumberTheory.CountingAppearancesProgressionsFirstPrimes
public import MathlibExt.NumberTheory.CountingAppearancesProgressionsFreeCount
public import MathlibExt.NumberTheory.CountingAppearancesProgressionsAvailableCountDistinctPrimes
public import MathlibExt.NumberTheory.CountingAppearancesProgressionsOccupiedRecurrence
public import MathlibExt.NumberTheory.CountingAppearancesProgressionsFreeCountSucc
public import MathlibExt.NumberTheory.CountingAppearancesProgressionsAvailableCountThreePrimes
public import MathlibExt.NumberTheory.CountingAppearancesProgressionsFirstPrimesDetRecurrence

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.NumberTheory.CountingAppearancesProgressionsWanted

end MathlibExt.NumberTheory.CountingAppearancesProgressionsWanted
