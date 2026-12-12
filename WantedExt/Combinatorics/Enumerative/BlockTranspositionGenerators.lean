/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Set.Card
public import MathlibExt.Combinatorics.Enumerative.PatternContainment
public import WantedExt.Complexity.NPComplete.SortingByTranspositionsWanted

/-!
# Generators of the block-transposition balls

Ordinary and prefix block transpositions exchange two adjacent nonempty factors.
The prefix case requires the first factor to start at the beginning of the word.
The generators are maximal among the plus irreducible permutations in the ball,
not the minimal permutations outside the ball.
-/

@[expose] public section

namespace BlockTranspositionPatterns

open MathlibExt.Combinatorics.Enumerative.OddFibonacciWanted (HasPattern)
open MetaMathlibExt.Complexity.NPComplete.SortingByTranspositions (transposition)

/-- A block transposition either allows any first cut or requires the first cut at zero.

Source: Giulio Cerbai and Luca Ferrari, *Permutation patterns in genome rearrangement problems*,
GASCom 2018, pp. 124–131; arXiv:1808.02653, Section 1. -/
inductive MoveKind where
  | ordinary
  | prefix
  deriving DecidableEq

/-- A permutation is plus irreducible if no adjacent pair consists of consecutive values
in increasing order.

Source: Giulio Cerbai and Luca Ferrari, *Permutation patterns in genome rearrangement problems*,
GASCom 2018, pp. 124–131; arXiv:1808.02653, Section 2. -/
def IsPlusIrreducible {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j : Fin n, i.val + 1 = j.val → (π i).val + 1 ≠ (π j).val

/-- Membership in the radius-`k` ball: at most `k` block transpositions of the selected kind
sort the zero-based one-line notation of `π` to the identity. A move with cuts `i < j < l ≤ n`
exchanges the blocks `[i, j)` and `[j, l)`, with `i = 0` in the prefix case. There are no fixed
sentinel entries.

Source: Giulio Cerbai and Luca Ferrari, *Permutation patterns in genome rearrangement problems*,
GASCom 2018, pp. 124–131; arXiv:1808.02653, Section 1. -/
def SortableWithin {n : ℕ} (kind : MoveKind) (k : ℕ) (π : Equiv.Perm (Fin n)) : Prop :=
  ∃ moves : List (ℕ × ℕ × ℕ),
    moves.length ≤ k ∧
    (∀ o ∈ moves, o.1 < o.2.1 ∧ o.2.1 < o.2.2 ∧ o.2.2 ≤ n ∧
      (kind = .prefix → o.1 = 0)) ∧
    moves.foldl (fun p o => transposition p o.1 o.2.1 o.2.2)
      (List.ofFn fun i => (π i).val) = List.range n

/-- A generator is a plus irreducible member of the ball that is maximal under classical
pattern containment among the plus irreducible members of the ball, of every length.

Source: Giulio Cerbai and Luca Ferrari, *Permutation patterns in genome rearrangement problems*,
GASCom 2018, pp. 124–131; arXiv:1808.02653, Sections 2 and 3. -/
def IsGenerator {n : ℕ} (kind : MoveKind) (k : ℕ) (π : Equiv.Perm (Fin n)) : Prop :=
  IsPlusIrreducible π ∧ SortableWithin kind k π ∧
    ∀ (m : ℕ) (σ : Equiv.Perm (Fin m)), IsPlusIrreducible σ → SortableWithin kind k σ →
      HasPattern σ π → HasPattern π σ

/-- **Generators of a block-transposition ball.** At positive radius `k`, the generators
are exactly the plus irreducible permutations of length `3k + 1` for ordinary moves,
or `2k + 1` for prefix moves, whose distance is exactly `k` (sortable within `k` moves
but not within `k - 1` moves).

Source: Giulio Cerbai and Luca Ferrari, *Permutation patterns in genome rearrangement problems*,
GASCom 2018, pp. 124–131; arXiv:1808.02653, Theorems 2.4 and 3.2. -/
public theorem_wanted isGenerator_iff {n k : ℕ} (hk : 0 < k) (kind : MoveKind)
    (π : Equiv.Perm (Fin n)) :
    IsGenerator kind k π ↔
      n = (if kind = .prefix then 2 else 3) * k + 1 ∧
        IsPlusIrreducible π ∧ SortableWithin kind k π ∧ ¬ SortableWithin kind (k - 1) π

/-- **Number of prefix block-transposition generators.** At positive radius `k`, there are
`(2k)! / 2^k` generators of length `2k + 1`, the length of every prefix generator in the
preceding characterization.

Source: Giulio Cerbai and Luca Ferrari, *Permutation patterns in genome rearrangement problems*,
GASCom 2018, pp. 124–131; arXiv:1808.02653, Theorems 3.2 and 3.3. -/
public theorem_wanted prefix_generator_count (k : ℕ) (hk : 0 < k) :
    ({π : Equiv.Perm (Fin (2 * k + 1)) | IsGenerator .prefix k π} : Set _).ncard =
      (2 * k).factorial / 2 ^ k

end BlockTranspositionPatterns
