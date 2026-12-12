/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Grid

/-!
# Stages of the grid-matrix emitter

The machine that writes the oracle query `GridRule.query` runs in three stages, each a function
on raw bit lists:

1. `items`: the formula is turned into the list of the matrix's vertices, each an *item*
   `(d, a, b, c)`: a descriptor code `d` (slot and boundary flags of its cell, offset kind and
   ladder-boundary flags) and its row `a`, column `b` and ladder index `c`, written in unary
   (`itemBits`).
2. `pairBits`: for every ordered pair of items, in row-major order, a bit computed by a finite
   rule from the two descriptors and the comparisons of the three coordinates (`Cmp`), preceded
   by the number of items in unary (`pairStage`).
3. `frameEntries`: the unary count and the bits become the canonical encoding of the pair of the
   dimension and the list of `0`/`1` entries.

This module defines the stage specifications and the grid instance of each.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Grid

open Cslib.Complexity.DenseSAT

/-! ### Items -/

/-- **Unary block.** `n` ones followed by a zero. -/
def unary (n : ℕ) : List Bool := List.replicate n true ++ [false]

/-- **Bits of an item** `(d, a, b, c)`: the four numbers in unary, in this order. -/
def itemBits (x : ℕ × ℕ × ℕ × ℕ) : List Bool :=
  unary x.1 ++ unary x.2.1 ++ unary x.2.2.1 ++ unary x.2.2.2

/-- **Bits of a list of items.** The concatenation, in order, of the bits of the items of the
list. -/
def itemsBits (xs : List (ℕ × ℕ × ℕ × ℕ)) : List Bool := xs.flatMap itemBits

/-! ### Pairwise bits -/

/-- **Comparison of a second coordinate with a first.** The four outcomes of comparing a natural
number $b$ with a natural number $a$: $b < a$, $b = a$, $b = a + 1$ and $b > a + 1$. -/
inductive Cmp
  /-- The second is smaller. -/
  | lt
  /-- They are equal. -/
  | eq
  /-- The second is the successor of the first. -/
  | succ
  /-- The second exceeds the successor of the first. -/
  | gt
  deriving DecidableEq

/-- **The comparison of `b` with `a`.** For $a, b \in \mathbb{N}$, the outcome `lt` if
$b < a$, `eq` if $b = a$, `succ` if $b = a + 1$ and `gt` if $b > a + 1$. -/
def cmpCoord (a b : ℕ) : Cmp :=
  if b < a then .lt else if b = a then .eq else if b = a + 1 then .succ else .gt

/-- **Pairwise bits.** For a rule `f` on descriptor codes and coordinate comparisons, the bits
`f d d' (cmpCoord a a') (cmpCoord b b') (cmpCoord c c')` over all ordered pairs of items
`(d, a, b, c)` and `(d', a', b', c')`, the first item in the outer loop. -/
def pairBits (f : ℕ → ℕ → Cmp → Cmp → Cmp → Bool) (xs : List (ℕ × ℕ × ℕ × ℕ)) : List Bool :=
  xs.flatMap fun x => xs.map fun y =>
    f x.1 y.1 (cmpCoord x.2.1 y.2.1) (cmpCoord x.2.2.1 y.2.2.1) (cmpCoord x.2.2.2 y.2.2.2)

/-- **Output of the pair stage:** the number of items in unary, then the pairwise bits. -/
def pairStage (f : ℕ → ℕ → Cmp → Cmp → Cmp → Bool) (xs : List (ℕ × ℕ × ℕ × ℕ)) : List Bool :=
  unary xs.length ++ pairBits f xs

/-! ### Framing -/

/-- **Framing a matrix.** The canonical encoding of the dimension `n` and of the entries
`1` for `true` and `0` for `false`. -/
def frameEntries (n : ℕ) (bs : List Bool) : List Bool :=
  MetaMathlibExt.BitstringEncoding.bitEncode (n, bs.map fun b => if b then (1 : ℕ) else 0)

/-! ### The grid instance -/

/-- **Boundary flags code** of a coordinate `a` below `n`: `[a = 0] + 2 [a + 1 = n]`. -/
def bflags (n a : ℕ) : ℕ := (if a = 0 then 1 else 0) + (if a + 1 = n then 2 else 0)

/-- **Slot code:** `0` empty, `1` positive, `2` negative. -/
def slotCode : Option Bool → ℕ
  | none => 0
  | some true => 1
  | some false => 2

/-- **Decoding a slot code.** The slot $x_j = \mathrm{true}$ for the code $1$, the slot
$x_j = \mathrm{false}$ for the code $2$, and the empty slot for every other natural number. -/
def slotOfCode (n : ℕ) : Option Bool :=
  if n = 1 then some true else if n = 2 then some false else none

namespace GridRule

variable (g : GridRule)

/-- **Number of offset kinds**, `B₀ + B₁ + 1`. -/
def nKinds : ℕ := g.B₀ + g.B₁ + 1

/-- **Descriptor code** of a vertex from its slot code `p`, row flags `fr`, column flags `fs`,
offset kind `κ` and ladder flags `fj`: `p + 3 (fr + 4 (fs + 4 (κ + K fj)))` with `K` the number
of offset kinds. -/
def descCode (p fr fs κ fj : ℕ) : ℕ := p + 3 * (fr + 4 * (fs + 4 * (κ + g.nKinds * fj)))

/-- **The item of a vertex of the grid matrix.** For a grid rule $g$, a dense CNF formula
$\varphi$, $m, V, k \in \mathbb{N}$ and a vertex index $i$, write $i = (r (V + 1) + s) B + \alpha$
with $B$ the block size and $\alpha < B$, $s \le V$. The item of $i$ is the quadruple of the
descriptor code of the slot code of cell $(r, s)$, the boundary flags of $r$ below $m + 1$ and of
$s$ below $V + 1$, the offset kind of $\alpha$ and the boundary flags of the ladder index of
$\alpha$ below $k$; the row $r$; the column $s$; and the ladder index of $\alpha$. -/
def item (φ : CNF) (m V k i : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let B := g.blockSize k
  let α := i % B
  let r := i / B / (V + 1)
  let s := i / B % (V + 1)
  (g.descCode (slotCode (cellSlot φ r s)) (bflags (m + 1) r) (bflags (V + 1) s)
    (g.kind k α).val (bflags k (g.ladderIdx k α)), r, s, g.ladderIdx k α)

/-- **The items of the grid matrix.** The items of the vertices $0, 1, \dots, N - 1$ of the
grid matrix of size $N$, in this order. -/
def items (φ : CNF) (m V k : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  (List.range (g.size m V k)).map (g.item φ m V k)

/-- **Features from a comparison and two boundary-flag codes.** For an outcome $c$ of a
comparison and natural numbers $f, f'$, the features whose first three components say whether
$c$ is `lt`, `eq` or `succ`, and whose last four components are bit $0$ of $f$, bit $1$ of $f$,
bit $0$ of $f'$ and bit $1$ of $f'$. -/
def featOf (c : Cmp) (f f' : ℕ) : Feat :=
  ⟨c = .lt, c = .eq, c = .succ, f % 2 = 1, f / 2 % 2 = 1, f' % 2 = 1, f' / 2 % 2 = 1⟩

/-- **Offset kind from a descriptor code.** For a grid rule with $K$ offset kinds and a natural
number $d$, the kind $\lfloor d / 48 \rfloor \bmod K$. -/
def kindOf (d : ℕ) : Fin g.nKinds :=
  ⟨d / 3 / 4 / 4 % g.nKinds, Nat.mod_lt _ (by simp [nKinds])⟩

/-- **The finite rule of the pair stage.** For a grid rule $g$, two descriptor codes $d, d'$ and
the outcomes $c_r, c_s, c_j$ of comparing the rows, the columns and the ladder indices of two
vertices, the entry rule of $g$ applied to the slots decoded from $d \bmod 3$ and $d' \bmod 3$,
the row features of $c_r$ with the row flags of $d$ and $d'$, the column features of $c_s$ with
their column flags, the offset kinds of $d$ and $d'$, and the ladder features of $c_j$ with their
ladder flags. -/
def pairRule (d d' : ℕ) (cr cs cj : Cmp) : Bool :=
  g.rule (slotOfCode (d % 3)) (slotOfCode (d' % 3)) (featOf cr (d / 3 % 4) (d' / 3 % 4))
    (featOf cs (d / 3 / 4 % 4) (d' / 3 / 4 % 4)) (g.kindOf d) (g.kindOf d')
    (featOf cj (d / 3 / 4 / 4 / g.nKinds) (d' / 3 / 4 / 4 / g.nKinds))

/-- **The ladder length used by the emitter:** `k = 2 X + V + 1` for `X` literal slots. -/
def ladderLen (φ : CNF) (V : ℕ) : ℕ := 2 * numLits φ + V + 1

end GridRule

end MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Grid
