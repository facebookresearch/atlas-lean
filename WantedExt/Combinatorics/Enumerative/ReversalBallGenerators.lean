/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Order.Minimal
public import MathlibExt.Combinatorics.Enumerative.PegReversals
public import CSLibExt.Bioinformatics.Rearrangement.SortingByReversals
public import WantedExt.Complexity.NPComplete.PancakeFlippingWanted

/-!
# Generators of ordinary reversal balls

The generators are maximal among the clean compact pegs *in the decorated ball*, not among
all pegs of a given length. Their grids are classes of ordinary permutations. For the ordinary
sorting problems we use the one-based, one-line notation of a permutation of `Fin n`.

Reference: G. Cerbai and L. Ferrari, *Permutation patterns in genome rearrangement problems:
the reversal model*, Discrete Applied Mathematics 279 (2020), 34–48; arXiv:1903.08774,
Theorem 2.7 and Corollary 2.9 (intervals), Proposition 3.1 and Theorems 3.2–3.3 (prefixes).
-/

@[expose] public section

namespace ReversalPattern

open Cslib.Bioinformatics.Rearrangement.SortingByReversals (USortableIn)
open MetaMathlibExt.Complexity.NPComplete.PancakeFlipping (PancakeFlippingFeasible)

/-- **Interval-reversal generators.** For positive `k` the clean compact maximal elements of the
oriented ball form a finite generating family for ordinary permutations sortable in at most `k`
interval reversals. Each has `2 * k + 1` entries, no dots and oriented distance exactly `k`. -/
public theorem_wanted interval_generators (k : ℕ) (hk : 0 < k) :
    ∃ G : Finset Peg,
      (∀ p, p ∈ G ↔ Maximal (fun q : Peg => q.Clean ∧ q.InBall .interval k) p) ∧
      (∀ p ∈ G, p.size = 2 * k + 1 ∧ (∀ i, p.mark i ≠ 0) ∧ ¬ p.InBall .interval (k - 1)) ∧
      ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
        (∃ j ≤ k, USortableIn j n (List.ofFn fun i => Int.ofNat ((σ i).val + 1))) ↔
          ∃ p ∈ G, p.InGrid σ

/-- **Prefix-reversal generators.** There are exactly `k!` maximal clean compact pegs in the
oriented prefix ball of radius `k`. Their ordinary monotone inflations are precisely the
permutations sortable in at most `k` prefix reversals. -/
public theorem_wanted prefix_generators (k : ℕ) :
    ∃ G : Finset Peg, G.card = k.factorial ∧
      (∀ p, p ∈ G ↔ Maximal (fun q : Peg => q.Clean ∧ q.InBall .initial k) p) ∧
      ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
        PancakeFlippingFeasible (List.ofFn (fun i => (σ i).val + 1), k) ↔ ∃ p ∈ G, p.InGrid σ

end ReversalPattern
