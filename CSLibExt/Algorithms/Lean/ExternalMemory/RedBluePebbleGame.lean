/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.ExternalMemory.RedBluePebbleMoves
public import Mathlib.Data.ENat.Lattice

/-!
# The minimum I/O complexity of the Hong–Kung red–blue pebble game

`minIO G S` is the least I/O cost of a complete calculation of a computation DAG `G` with `S` red
pebbles, in the red–blue pebble game of
`CSLibExt.Algorithms.Lean.ExternalMemory.RedBluePebbleMoves`. It is `⊤` when there is no complete
calculation; when `S` exceeds every in-degree there is one (`exists_complete`), so `minIO_lt_top`.

## References

* J.-W. Hong and H. T. Kung, "I/O Complexity: The Red-Blue Pebble Game", Proceedings of the 13th
  Annual ACM Symposium on Theory of Computing (STOC '81), 1981, pp. 326–333,
  doi:10.1145/800076.802486, Section 2.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.ExternalMemory.RedBluePebbleGame

open Cslib.Algorithms.Lean.Parallel.Brent

variable {n : ℕ}

/-- **The Hong–Kung red–blue pebble game: the minimum I/O complexity `Q(G, S)`.** On a computation
DAG `G` the game has `S` red pebbles (fast memory) and unboundedly many blue pebbles (slow
memory). Initially the inputs (vertices without predecessors) hold blue pebbles and nothing else
holds a pebble. The rules are R1, place a red pebble on a vertex holding a blue pebble; R2, place a
blue pebble on a vertex holding a red pebble; R3, place a red pebble on a non-input vertex all of
whose predecessors hold red pebbles; R4, remove a pebble; a rule that places a red pebble is legal
only when at most `S` vertices then hold a red pebble. A complete calculation is a finite sequence
of legal moves after which every output (a vertex that is no vertex's predecessor) holds a blue
pebble; its I/O cost is the number of R1 and R2 moves, and `minIO G S` is the least I/O cost of
a complete calculation, as an extended natural number: `⊤` when there is no complete calculation
(when `S` exceeds every in-degree, `exists_complete` shows there is one).

Source: J.-W. Hong and H. T. Kung, "I/O Complexity: The Red-Blue Pebble Game", STOC '81 (1981),
Section 2. -/
noncomputable def minIO (G : Dag n) (S : ℕ) : ℕ∞ :=
  ⨅ (ms : List (Move n)) (_ : IsComplete G S ms), (ioCost ms : ℕ∞)

/-- The cost of a complete calculation bounds the minimum I/O complexity. -/
theorem minIO_le {G : Dag n} {S : ℕ} {ms : List (Move n)} (h : IsComplete G S ms) :
    minIO G S ≤ ioCost ms :=
  iInf₂_le ms h

/-- When the capacity is large enough, the minimum I/O complexity is finite. -/
theorem minIO_lt_top {G : Dag n} {S : ℕ} (h : CapacityOK G S) : minIO G S < ⊤ := by
  obtain ⟨ms, hms⟩ := exists_complete h
  exact lt_of_le_of_lt (minIO_le hms) (ENat.natCast_lt_top _)

end Cslib.Algorithms.Lean.ExternalMemory.RedBluePebbleGame
