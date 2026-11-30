/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The Meta notice above covers ATLAS integration changes.
Original upstream code retains its original license notices below.
-/

/-
Imported from formal-math with the original source and Apache-2.0 notice retained below.
The ATLAS integration adds this header; see OpenConjectures/SOURCES.md.
-/

/-
Copyright (c) 2026 Codex Rowan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex Rowan
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Computability.Partrec

/-!
# A computable family of graphs avoiding triangular books

The triangular book with `k` pages consists of one spine edge and `k` vertices
adjacent to both endpoints of that edge. Copies need not be induced.
The output bits use the upper triangle in column major order.
-/

@[expose] public section

namespace BookRamseyNumbers

/-- The triangular book with `k` pages, including its two spine vertices. -/
def bookGraph (k : ℕ) : SimpleGraph (Fin (k + 2)) :=
  SimpleGraph.fromRel fun u _ => u.val < 2

/-- The position of `{i, j}` for `i < j` in the column major upper triangle. -/
def adjacencyIndex (i j : ℕ) : ℕ := j * (j - 1) / 2 + i

/-- Decode bits on the specified vertex set; absent bits are not edges. -/
def adjacencyGraph (N : ℕ) (bits : List Bool) : SimpleGraph (Fin N) :=
  SimpleGraph.fromRel fun u v =>
    u.val < v.val ∧ bits[adjacencyIndex u.val v.val]? = some true

/-- Exact output length and the two required non-induced book exclusions. -/
def validOutput (n : ℕ) (bits : List Bool) : Prop :=
  let N := 4 * n - 2
  bits.length = N * (N - 1) / 2 ∧
    ¬ SimpleGraph.IsContained (bookGraph (n - 1)) (adjacencyGraph N bits) ∧
    ¬ SimpleGraph.IsContained (bookGraph n) (adjacencyGraph N bits)ᶜ

/-- One computable function supplies a valid graph for every positive input. -/
def conjecture : Prop :=
  ∃ solution : ℕ → List Bool,
    Computable solution ∧ ∀ n : ℕ, 1 ≤ n → validOutput n (solution n)

end BookRamseyNumbers
