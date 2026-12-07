/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Erdős problem 427
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Order.Interval.Finset.Basic
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.NumberTheory.ErdosProblem427Wanted

/-- For every start index `n` and nonzero `d`, some nonempty run of consecutive primes `Nat.nth
Nat.Prime i`, `n ≤ i < n + k`, has sum divisible by `d` (zero-based indexing). -/
def primeSumDivisible : Prop :=
  ∀ n d : ℕ, d ≠ 0 → ∃ k : ℕ, k ≠ 0 ∧
    d ∣ ∑ i ∈ Finset.Ico n (n + k), i.nth Nat.Prime

/--
Resolved true: Positive. For a fixed starting index n and modulus d, Shiu gives a run of d
consecutive primes all congruent to 1 mod d after index n. The partial sums across that run take
every residue mod d, so some k>0 has d dividing p_{n+1}+...+p_{n+k} (Pilatte's argument, as
recorded). The Lean target uses zero-based Nat.nth, so its sum over [n, n+k) is the source's
p_{n+1}+...+p_{n+k}. k≠0 excludes the empty sum and d≠0 excludes the degenerate modulus. The
upstream Lean proof is only conditional on Shiu, but Shiu's theorem is peer-reviewed. This
records external mathematics; no external Lean proof was replayed or imported by this migration.
Source: Erdos Problems #427, https://www.erdosproblems.com/427; D. K. L. Shiu, Strings of
congruent primes, J. London Math. Soc. (2) 61 (2000), no. 2, 359-373,
https://doi.org/10.1112/S0024610799007863. Moved from
`OpenConjectures/NumberTheory/ErdosProblem427`.
-/
public theorem_wanted primeSumDivisible_holds : primeSumDivisible

end MathlibExt.NumberTheory.ErdosProblem427Wanted
