/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Digraph.FiniteDAG

/-!
# The caterpillar tree shape

The rooted binary caterpillar with `n` leaves, as a digraph on `Fin (2 * n - 1)` whose spine
vertices `0, …, n - 2` each have a leaf child, and its root `0`.

Source: M. Fischer, T. N. Hamann and K. Wicke, "Metaconcepts of rooted tree balance",
Bulletin of Mathematical Biology 87(9) (2025), 134, Section 2.1 (p. 8),
https://doi.org/10.1007/s11538-025-01509-y.
-/

@[expose] public section

namespace Digraph

/-- **The caterpillar tree shape with `n` leaves.** For `n ≥ 1`, the rooted binary
caterpillar with `n` leaves as a labelled digraph on `Fin (2 * n - 1)`: vertices
`0, …, n - 2` form the internal spine and vertices `n - 1, …, 2 * n - 2` are the
leaves. Edges point from parent to child: `u → v` exactly when `u < n - 1` and one
of these holds: `v = u + 1 < n - 1` (spine edge), `v = n - 1 + u` (leaf child of
spine vertex `u`), or `u = n - 2` and `v = 2 * n - 2` (second leaf child of the last
spine vertex). For `n = 1`, this is the one-vertex tree. `caterpillar 0` is the
empty digraph on `Fin 0`, which is not a rooted tree. -/
abbrev caterpillar (n : ℕ) : Digraph (Fin (2 * n - 1)) where
  Adj u v := u.val < n - 1 ∧
    ((v.val = u.val + 1 ∧ v.val < n - 1) ∨
      v.val = n - 1 + u.val ∨ (u.val = n - 2 ∧ v.val = 2 * n - 2))

/-- **Root of the caterpillar.** The vertex `0` of `Fin (2 * n - 1)`, which is the top
spine vertex of `caterpillar n`, or the single vertex when `n = 1`. The proof `1 ≤ n`
makes `0 < 2 * n - 1`. -/
def caterpillarRoot (n : ℕ) (hn : 1 ≤ n) : Fin (2 * n - 1) :=
  ⟨0, by omega⟩

end Digraph
