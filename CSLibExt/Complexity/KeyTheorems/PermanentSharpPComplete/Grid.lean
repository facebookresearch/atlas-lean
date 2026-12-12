/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Defs
public import MathlibExt.Computability.BinaryNatEncoding

/-!
# Grid matrices given by a finite local rule

A *grid rule* describes a square matrix whose vertices are laid out on a grid of cells
`(r, s)` with `r ≤ m` and `s ≤ V`, each cell holding a block of `B₀ + B₁ k` vertices: `B₀` fixed
vertices and `B₁` ladders of `k` vertices each. Cell `(r, s)` with `r, s ≥ 1` carries slot
`s - 1` of clause `r - 1` of a dense CNF formula; the cells of row `0` and column `0` carry no
slot. The entry between two vertices is a Boolean computed by a fixed finite rule from the slots
of their cells, the comparison features of their coordinates, their offset kinds and the
comparison features of their ladder indices.

This module fixes the shape and the row-major encoding `gridQuery` of such matrices; it states
no property of the permanent.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Grid

open Cslib.Complexity.DenseSAT

/-- **Comparison features of two coordinates.** For a bound $n$ and coordinates $a, b$, the
booleans $b < a$, $b = a$, $b = a + 1$, $a = 0$, $a + 1 = n$, $b = 0$ and $b + 1 = n$. -/
structure Feat where
  /-- The second coordinate is smaller. -/
  lt : Bool
  /-- The coordinates are equal. -/
  eq : Bool
  /-- The second coordinate is the successor of the first. -/
  succ : Bool
  /-- The first coordinate is `0`. -/
  first : Bool
  /-- The first coordinate is the last one. -/
  last : Bool
  /-- The second coordinate is `0`. -/
  first' : Bool
  /-- The second coordinate is the last one. -/
  last' : Bool
  deriving DecidableEq

/-- **The comparison features of `a` and `b` below `n`.** For $n, a, b \in \mathbb{N}$, the
features whose components are, in order, the truth values of $b < a$, $b = a$, $b = a + 1$,
$a = 0$, $a + 1 = n$, $b = 0$ and $b + 1 = n$. -/
def feat (n a b : ℕ) : Feat :=
  ⟨decide (b < a), decide (b = a), decide (b = a + 1), decide (a = 0), decide (a + 1 = n),
    decide (b = 0), decide (b + 1 = n)⟩

/-- **A finite local rule for grid matrices.** It fixes the number `B₀` of fixed vertices and
the number `B₁` of ladders per cell, and the entry rule: from the slots of the two cells, the
row features, the column features, the two offset kinds (a fixed vertex or a ladder) and the
ladder-index features, a Boolean entry. -/
structure GridRule where
  /-- Fixed vertices per cell. -/
  B₀ : ℕ
  /-- Ladders per cell. -/
  B₁ : ℕ
  /-- The entry rule. -/
  rule : Option Bool → Option Bool → Feat → Feat → Fin (B₀ + B₁ + 1) → Fin (B₀ + B₁ + 1) →
    Feat → Bool

namespace GridRule

variable (g : GridRule)

/-- **Block size.** A cell has `B₀ + B₁ k` vertices. -/
def blockSize (k : ℕ) : ℕ := g.B₀ + g.B₁ * k

/-- **Matrix size.** `(m + 1) (V + 1)` cells of `B₀ + B₁ k` vertices. -/
def size (m V k : ℕ) : ℕ := (m + 1) * (V + 1) * g.blockSize k

/-- **Offset kind.** Offset `α < B₀` has kind `α` (fixed vertex `α`); offset `B₀ + ℓ k + j` with
`ℓ < B₁` and `j < k` has kind `B₀ + ℓ` (vertex `j` of ladder `ℓ`); larger offsets have kind
`B₀ + B₁`. -/
def kind (k α : ℕ) : Fin (g.B₀ + g.B₁ + 1) :=
  if h : α < g.B₀ then ⟨α, by omega⟩
  else if h' : (α - g.B₀) / k < g.B₁ then ⟨g.B₀ + (α - g.B₀) / k, by omega⟩
  else ⟨g.B₀ + g.B₁, by omega⟩

/-- **Ladder index of an offset** (`0` for fixed vertices). -/
def ladderIdx (k α : ℕ) : ℕ := if α < g.B₀ then 0 else (α - g.B₀) % k

end GridRule

/-- **Slot of a cell.** Cell `(r, s)` with `r, s ≥ 1` carries slot `s - 1` of clause `r - 1`;
other cells carry no slot. -/
def cellSlot (φ : CNF) (r s : ℕ) : Option Bool :=
  if r = 0 ∨ s = 0 then none else (φ.getD (r - 1) []).getD (s - 1) none

namespace GridRule

variable (g : GridRule)

/-- **Entry of a grid matrix.** Vertex `i` lies in cell `(r, s)` at offset `α`, where
`i = ((r (V + 1) + s) B + α)` with `B` the block size; the entry between vertices `i` and `i'` is
the rule applied to their slots and features. -/
def entry (φ : CNF) (m V k i i' : ℕ) : Bool :=
  let B := g.blockSize k
  let α := i % B
  let r := i / B / (V + 1)
  let s := i / B % (V + 1)
  let α' := i' % B
  let r' := i' / B / (V + 1)
  let s' := i' / B % (V + 1)
  g.rule (cellSlot φ r s) (cellSlot φ r' s') (feat (m + 1) r r') (feat (V + 1) s s')
    (g.kind k α) (g.kind k α') (feat k (g.ladderIdx k α) (g.ladderIdx k α'))

/-- **The entries of a grid matrix in row-major order**, as natural numbers `0` or `1`. -/
def entries (φ : CNF) (m V k : ℕ) : List ℕ :=
  let N := g.size m V k
  (List.range (N * N)).map fun t => if g.entry φ m V k (t / N) (t % N) then 1 else 0

/-- **The oracle query of a grid matrix:** the bitstring encoding of its dimension and its
entries in row-major order, the input format of the permanent function. -/
def query (φ : CNF) (m V k : ℕ) : List Bool :=
  MetaMathlibExt.BitstringEncoding.bitEncode (g.size m V k, g.entries φ m V k)

end GridRule

end MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Grid
