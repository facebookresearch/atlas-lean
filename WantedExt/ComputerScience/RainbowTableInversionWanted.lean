/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Fintype.Basic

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

* `rainbowChain`: the chain `x 0, …, x t` with `x (i + 1) = R (i + 1) (f (x i))`.
* `rainbowChainCounted`: the chain together with its number of `f`-evaluations.
* `rainbowEndpoint`, `rainbowTableList`: the `m` stored endpoints, one per starting point.
* `rainbowSuffix`, `rainbowSuffixCounted`: the online suffix chain rebuilt from column `j`.
* `rainbowRegenCounted`: sequential regeneration of one stored chain with its `f`-count.
* `rainbowCovered`: `y` appears as an `f`-value in a stored chain.
* `rainbowSearch`: the online phase over a precomputed table, with its `f`-evaluation
  and regeneration counts.
* `rainbowPrecomputeEvals`: the number of `f`-evaluations used building the `m` chains.
* `rainbowTableInversion`: correctness and deterministic costs of the table.

A Hellman table is the case of a single reduction function per table (`R` constant).
During precomputation a chain whose endpoint duplicates a stored one is discarded, which
is the `Function.Injective` hypothesis on the stored endpoints.
-/

@[expose] public section

namespace Cslib.Crypto.RainbowTable

/-- The rainbow chain from `x₀`: `x 0 = x₀` and `x (i + 1) = R (i + 1) (f (x i))`. -/
def rainbowChain {X : Type*} (f : X → X) (R : ℕ → X → X) (x₀ : X) : ℕ → X
  | 0 => x₀
  | i + 1 => R (i + 1) (f (rainbowChain f R x₀ i))

/-- The rainbow chain together with its number of `f`-evaluations: one per step. -/
def rainbowChainCounted {X : Type*} (f : X → X) (R : ℕ → X → X) (x₀ : X) : ℕ → X × ℕ
  | 0 => (x₀, 0)
  | i + 1 => let (x, c) := rainbowChainCounted f R x₀ i; (R (i + 1) (f x), c + 1)

/-- The stored endpoint of one table chain: the chain point at column `t`. -/
def rainbowEndpoint {X : Type*} (f : X → X) (R : ℕ → X → X) {m : ℕ}
    (starts : Fin m → X) (t : ℕ) (j : Fin m) : X :=
  rainbowChain f R (starts j) t

/-- The stored table: the `m` pairs of starting point and endpoint. -/
def rainbowTableList {X : Type*} (f : X → X) (R : ℕ → X → X) {m : ℕ}
    (starts : Fin m → X) (t : ℕ) : List (X × X) :=
  List.ofFn fun j : Fin m => (starts j, rainbowEndpoint f R starts t j)

/-- The online suffix chain rebuilt from column `j`: `R j y` followed by the remaining
steps. -/
def rainbowSuffix {X : Type*} (f : X → X) (R : ℕ → X → X) (y : X) (j : ℕ) : ℕ → X
  | 0 => R j y
  | k + 1 => R (j + k + 1) (f (rainbowSuffix f R y j k))

/-- The online suffix chain together with its number of `f`-evaluations: one per step,
none for the initial `R j y`. -/
def rainbowSuffixCounted {X : Type*} (f : X → X) (R : ℕ → X → X) (y : X) (j : ℕ) :
    ℕ → X × ℕ
  | 0 => (R j y, 0)
  | k + 1 =>
    let (x, c) := rainbowSuffixCounted f R y j k; (R (j + k + 1) (f x), c + 1)

/-- Sequential regeneration of the chain from `x₀`: examine its first `t` points in
order, computing `f` once per point for both the preimage check and the next step.
Returns the preimage found, if any, with the number of `f`-evaluations spent. -/
def rainbowRegenCounted {X : Type*} [DecidableEq X] (f : X → X) (R : ℕ → X → X)
    (x₀ : X) (t : ℕ) (y : X) : Option X × ℕ :=
  go t 0 x₀ 0
where
  go : ℕ → ℕ → X → ℕ → Option X × ℕ
    | 0, _, _, c => (none, c)
    | fuel + 1, i, x, c =>
      let v := f x
      if v = y then (some x, c + 1)
      else go fuel (i + 1) (R (i + 1) v) (c + 1)

/-- `y` is covered by the table when it appears as a value `f x` at some chain point
before column `t` of some stored chain. -/
def rainbowCovered {X : Type*} (f : X → X) (R : ℕ → X → X) {m : ℕ}
    (starts : Fin m → X) (t : ℕ) (y : X) : Prop :=
  ∃ (j : Fin m) (i : ℕ), i < t ∧ f (rainbowChain f R (starts j) i) = y

/-- The outcome of the online phase: the preimage found, if any, with the number of
`f`-evaluations spent rebuilding suffix chains, the number of chain regenerations,
and the total `f`-evaluations spent inside regenerations. -/
structure RainbowSearchResult (X : Type*) where
  /-- The preimage returned, if the search found one. -/
  preimage : Option X
  /-- `f`-evaluations spent rebuilding online suffix chains. -/
  lookupEvals : ℕ
  /-- Stored chains regenerated after an endpoint match. -/
  regenCount : ℕ
  /-- `f`-evaluations spent inside regenerations, including preimage checks. -/
  regenEvals : ℕ

/-- The online phase over a precomputed `table`: for `j = t, …, 1`, rebuild the suffix
chain from column `j` starting with `R j y` and look its endpoint up in the table; on
a match, regenerate that stored chain sequentially and check it for a preimage of `y`,
moving on after a false alarm. The table is passed in so the search never rebuilds
stored endpoints; only suffix steps and regeneration steps count `f`-evaluations. -/
def rainbowSearch {X : Type*} [DecidableEq X] (f : X → X) (R : ℕ → X → X)
    (table : List (X × X)) (t : ℕ) (y : X) : RainbowSearchResult X :=
  go t
where
  go : ℕ → RainbowSearchResult X
    | 0 => ⟨none, 0, 0, 0⟩
    | fuel + 1 =>
      let j := fuel + 1
      let (cand, c0) := rainbowSuffixCounted f R y j (t - j)
      match table.find? (fun p => decide (p.2 = cand)) with
      | none =>
        let rest := go fuel
        ⟨rest.preimage, c0 + rest.lookupEvals, rest.regenCount, rest.regenEvals⟩
      | some p =>
        let (found, c1) := rainbowRegenCounted f R p.1 t y
        match found with
        | some x => ⟨some x, c0, 1, c1⟩
        | none =>
          let rest := go fuel
          ⟨rest.preimage, c0 + rest.lookupEvals, 1 + rest.regenCount,
            c1 + rest.regenEvals⟩

/-- The number of `f`-evaluations used building the `m` stored chains. -/
def rainbowPrecomputeEvals {X : Type*} (f : X → X) (R : ℕ → X → X) {m : ℕ}
    (starts : Fin m → X) (t : ℕ) : ℕ :=
  ((List.finRange m).map fun j => (rainbowChainCounted f R (starts j) t).2).sum

/-- **Correctness and deterministic costs of rainbow-table inversion.** Let `f : X → X`
with `X` finite (so `N = Fintype.card X`), let `R j` be the reduction function at
column `j`, and let `starts` be `m` starting points whose stored endpoints are pairwise
distinct. Then a value appearing as `f x` in some stored chain is inverted to a
preimage by the online search over the precomputed table; building the `m` chains
evaluates `f` exactly `m * t` times; the table stores exactly `m` entries; the online
search uses at most `t * (t + 1) / 2` suffix evaluations of `f` and at most `t` chain
regenerations, with total regeneration evaluations at most `regenCount * t`; and each
sequential regeneration uses at most `t` evaluations of `f`. A Hellman table is the
case of a single reduction function per table.

Sources: M. E. Hellman, "A Cryptanalytic Time-Memory Trade-Off", IEEE Transactions on
Information Theory 26(4), 1980; P. Oechslin, "Making a Faster Cryptanalytic
Time-Memory Trade-Off", Advances in Cryptology (CRYPTO 2003), LNCS 2729, 2003;
D. Boneh and V. Shoup, "A Graduate Course in Applied Cryptography", version 0.6, 2023,
Section 18.7. -/
theorem_wanted rainbowTableInversion {X : Type*} [DecidableEq X] [Fintype X] {m t : ℕ}
    (f : X → X) (R : ℕ → X → X) (starts : Fin m → X)
    (hend : Function.Injective (rainbowEndpoint f R starts t)) :
    (∀ y, rainbowCovered f R starts t y →
      ∃ x, (rainbowSearch f R (rainbowTableList f R starts t) t y).preimage = some x ∧
        f x = y)
      ∧ rainbowPrecomputeEvals f R starts t = m * t
      ∧ (rainbowTableList f R starts t).length = m
      ∧ (∀ y, (rainbowSearch f R (rainbowTableList f R starts t) t y).lookupEvals ≤
          t * (t + 1) / 2 ∧
        (rainbowSearch f R (rainbowTableList f R starts t) t y).regenCount ≤ t ∧
        (rainbowSearch f R (rainbowTableList f R starts t) t y).regenEvals ≤
          (rainbowSearch f R (rainbowTableList f R starts t) t y).regenCount * t)
      ∧ (∀ x₀ y, (rainbowRegenCounted f R x₀ t y).2 ≤ t)

end Cslib.Crypto.RainbowTable

end
