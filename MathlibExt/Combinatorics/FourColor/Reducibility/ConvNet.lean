/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Nat.Choose.Basic
public meta import Lean.Elab.Term

/-!
# Conversion networks between trace layouts

The reducibility check stores sets of ring traces of a ring of size `n` in two layouts:

* the *base-3 layout*: the valid trace `[e₀, …, e_{n-1}]` (colours in `{c1, c2, c3}` with zero
  Klein sum) is bit `∑_{i < n-1} dᵢ 3^i`, where `dᵢ ∈ {0, 1, 2}` encodes `eᵢ` (the last colour is
  determined by the others);
* the *packed layout*: traces are grouped by their number `k` of non-`c1` edges (`k` is even),
  each group holds one slot of `2^(k-1)` bits per `k`-set `P` of non-`c1` positions (in colex
  order), and bit `b` of a slot records the colours of the first `k - 1` positions of `P`
  (`c3` ↦ `1`); the colour of the last position of `P` is determined by the zero sum.

This file computes, at elaboration time, a Beneš network of delta swaps realising the
permutation from the base-3 layout to the packed layout. The network is untrusted data: the
reducibility check verifies its effect on coordinate vectors in the kernel.

## Main definitions

* `MetaMathlibExt.FourColor.ConvNet.dswap`: one delta swap.
* `MetaMathlibExt.FourColor.ConvNet.apply`, `MetaMathlibExt.FourColor.ConvNet.applyInv`: run a
  network forwards and backwards.
* `conv_net% n`: the elaborated network for rings of size `n`.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

namespace ConvNet

/-- **Delta swaps**: exchange bits `i` and `i + s` of `x` for every `i` set in the mask `m`:
`t = ((x >>> s) xor x) && m`, result `x xor t xor (t <<< s)`. -/
def dswap (x m s : ℕ) : ℕ :=
  let t := ((x >>> s) ^^^ x) &&& m
  x ^^^ t ^^^ (t <<< s)

/-- **Running a network**: apply the delta swaps `(m, s)` of the list in order. -/
def apply : List (ℕ × ℕ) → ℕ → ℕ
  | [], x => x
  | (m, s) :: net, x => apply net (dswap x m s)

/-- **Running a network backwards**: apply the delta swaps in reverse order; since delta swaps
are involutions this inverts `apply`. -/
def applyInv (net : List (ℕ × ℕ)) (x : ℕ) : ℕ := apply net.reverse x

/-- The number of bits of the packed group of traces with `k` non-`c1` edges on a ring of size
`n`: `C(n, k) 2^(k-1)` for `k ≥ 2`, one bit for `k = 0` when `n` is even, and none otherwise. -/
def groupWidth (n k : ℕ) : ℕ :=
  if k = 0 then (if n % 2 = 0 then 1 else 0) else if k % 2 = 1 then 0 else n.choose k * 2 ^ (k - 1)

/-- The offset of the packed group `k`: the total width of the groups `k' < k`. -/
def groupOffset (n k : ℕ) : ℕ := ((List.range k).map (groupWidth n)).sum

/-- `orShift a b k = a ||| (b <<< k)`; kept out of line so that the compiler does not fold the
literal trees of the networks back into single huge literals. -/
@[noinline] def orShift (a b k : ℕ) : ℕ := a ||| (b <<< k)

end ConvNet

namespace ConvNetMeta

open Lean Elab Term Meta

/-- Pascal's triangle up to row `n`: `(pascal n)[i][j] = C(i, j)` for `i, j ≤ n`. -/
meta def pascal (n : ℕ) : Array (Array ℕ) := Id.run do
  let mut t : Array (Array ℕ) := #[]
  for i in [0:n+1] do
    let mut row : Array ℕ := Array.replicate (n + 2) 0
    for j in [0:n+2] do
      let v := if j == 0 then 1 else if i == 0 then 0 else t[i-1]![j-1]! + t[i-1]![j]!
      row := row.set! j v
    t := t.push row
  return t

/-- Binomial coefficients (meta copy, by recursion on the first argument). -/
meta def binom (n k : ℕ) : ℕ := (pascal n)[n]![k]!

/-- Packed group widths (meta copy of `ConvNet.groupWidth`). -/
meta def gWidth (n k : ℕ) : ℕ :=
  if k = 0 then (if n % 2 = 0 then 1 else 0) else if k % 2 = 1 then 0 else binom n k * 2 ^ (k - 1)

/-- Packed group offsets (meta copy of `ConvNet.groupOffset`). -/
meta def gOffset (n k : ℕ) : ℕ := Id.run do
  let mut o := 0
  for j in [0:k] do o := o + gWidth n j
  return o

/-- Packed address of the valid trace with digits `ds` (length `n`, values `0, 1, 2`). -/
meta def packedAddr (n : ℕ) (tab : Array (Array ℕ)) (offs : Array ℕ) (ds : Array ℕ) : ℕ :=
  Id.run do
  let mut k := 0
  let mut rank := 0
  let mut b := 0
  for i in [0:n] do
    let d := ds[i]!
    if d != 0 then
      rank := rank + tab[i]![k + 1]!
      if d == 2 then b := b ||| (1 <<< k)
      k := k + 1
  -- drop the colour bit of the last non-c1 position
  let b' := if k = 0 then 0 else b &&& ((1 <<< (k - 1)) - 1)
  let slot := if k = 0 then 0 else rank * 2 ^ (k - 1)
  return offs[k]! + slot + b'

/-- The permutation from base-3 indices to packed addresses on `[0, 2^L)`. -/
meta def convPerm (n L : ℕ) : Array ℕ := Id.run do
  let N := 2 ^ L
  let m := 3 ^ (n - 1)
  let mut perm : Array ℕ := Array.replicate N N
  let mut used : Array Bool := Array.replicate N false
  let mut ds : Array ℕ := Array.replicate n 0
  let tab := pascal n
  let offs := (List.range (n + 1)).toArray.map (gOffset n)
  for t in [0:m] do
    -- digits of t
    let mut x := t
    let mut s := 0
    for i in [0:n-1] do
      let d := x % 3
      ds := ds.set! i d
      x := x / 3
      s := s ^^^ (d + 1)
    if s != 0 then
      ds := ds.set! (n - 1) (s - 1)
      let a := packedAddr n tab offs ds
      perm := perm.set! t a
      used := used.set! a true
  -- fill the remaining inputs with the unused outputs, in order
  let mut j := 0
  for t in [0:N] do
    if perm[t]! == N then
      while used[j]! do j := j + 1
      perm := perm.set! t j
      used := used.set! j true
  return perm

/-- Beneš routing: masks for the `2L - 1` stages of a network moving the element at input `i` to
output `perm[i]`, as one flat array (stage `s` occupies `[s 2^L, (s + 1) 2^L)`). Stage `d` (for
`d < L`) and stage `2L - 2 - d` use distance `2^(L-1-d)`. -/
meta partial def route (L : ℕ) (perm : Array ℕ) : Array Bool := Id.run do
  let N := 2 ^ L
  let mut masks : Array Bool := Array.replicate ((2 * L - 1) * N) false
  -- work list of subnetworks: (depth, base, local permutation)
  let mut work : Array (ℕ × ℕ × Array ℕ) := #[(0, 0, perm)]
  while !work.isEmpty do
    let (d, base, p) := work.back!
    work := work.pop
    let sz := p.size
    if sz == 2 then
      if p[0]! == 1 then
        masks := masks.set! ((L - 1) * N + base) true
      continue
    let half := sz / 2
    let mut inv : Array ℕ := Array.replicate sz 0
    for i in [0:sz] do inv := inv.set! p[i]! i
    -- side[i] = 0 (lower subnetwork) or 1 (upper) for the element at input i; 2 = unknown
    let mut side : Array ℕ := Array.replicate sz 2
    for i0 in [0:half] do
      if side[i0]! == 2 then
        let mut i := i0
        let mut go := true
        while go do
          side := side.set! i 0
          let ip := if i < half then i + half else i - half
          side := side.set! ip 1
          -- element ip goes upper; its output partner must come from lower
          let o := p[ip]!
          let op := if o < half then o + half else o - half
          let j := inv[op]!
          if side[j]! == 2 then i := j else go := false
    let mut pl : Array ℕ := Array.replicate half 0
    let mut pu : Array ℕ := Array.replicate half 0
    let inOff := d * N + base
    let outOff := (2 * L - 2 - d) * N + base
    for i in [0:half] do
      -- input switch i swaps when the element at the lower input goes upper
      let swapIn := side[i]! == 1
      if swapIn then masks := masks.set! (inOff + i) true
      let eL := if swapIn then i + half else i
      let eU := if swapIn then i else i + half
      pl := pl.set! i (p[eL]! % half)
      pu := pu.set! i (p[eU]! % half)
    for o in [0:half] do
      -- output switch o swaps when the element for output o comes from the upper subnetwork
      if side[inv[o]!]! == 1 then masks := masks.set! (outOff + o) true
    work := work.push (d + 1, base, pl)
    work := work.push (d + 1, base + half, pu)
  return masks

/-- Pack a bit array into a natural number (bit `i` = entry `i`), by divide and conquer. -/
meta partial def bitsToNat (a : Array Bool) (lo hi : ℕ) : ℕ :=
  if hi - lo ≤ 64 then Id.run do
    let mut x := 0
    for i in [lo:hi] do
      if a[i]! then x := x ||| (1 <<< (i - lo))
    return x
  else
    let mid := (lo + hi) / 2
    bitsToNat a lo mid ||| (bitsToNat a mid hi <<< (mid - lo))

/-- The network for rings of size `n`, as a list of (mask, distance) delta swaps. -/
meta def network (n : ℕ) : List (ℕ × ℕ) := Id.run do
  let m := 3 ^ (n - 1)
  let mut L := 1
  while 2 ^ L < m do L := L + 1
  let masks := route L (convPerm n L)
  let N := 2 ^ L
  let mut out := []
  for s in [0:2 * L - 1] do
    let d := if s < L then s else 2 * L - 2 - s
    out := out ++ [(bitsToNat masks (s * N) ((s + 1) * N), 2 ^ (L - 1 - d))]
  return out

/-- A natural number literal tree for the bits `[lo, hi)` of `a`: ranges of at most 4096 bits are
raw literals, larger ones `orShift low high (mid - lo)`. Small literals keep the
compiled form of the network cheap to emit (the decimal rendering of one huge literal is
quadratic in its size). -/
meta partial def bitsToExpr (a : Array Bool) (lo hi : ℕ) : Expr :=
  if hi - lo ≤ 4096 then mkRawNatLit (bitsToNat a lo hi)
  else
    let mid := lo + (hi - lo) / 2
    let low := bitsToExpr a lo mid
    let high := bitsToExpr a mid hi
    match high with
    | .lit (.natVal 0) => low
    | _ => mkApp3 (mkConst ``ConvNet.orShift) low high (mkRawNatLit (mid - lo))

/-- A natural number literal tree for `v < 2 ^ w` (`w` a power of two): `v` itself when
`w ≤ 4096`, otherwise `orShift low high (w / 2)` with the two halves of `v` (just `low` when
`high = 0`). -/
meta partial def natTreeExpr (v w : ℕ) : Expr :=
  if w ≤ 4096 then mkRawNatLit v
  else
    let h := w / 2
    let low := natTreeExpr (v % 2 ^ h) h
    let high := v >>> h
    if high = 0 then low
    else mkApp3 (mkConst ``ConvNet.orShift) low (natTreeExpr high h) (mkRawNatLit h)

/-- The literal tree of `v` (see `natTreeExpr`), with the smallest power-of-two width. -/
meta def natToTreeExpr (v : ℕ) : Expr := Id.run do
  let mut w := 4096
  while 2 ^ w ≤ v do w := 2 * w
  return natTreeExpr v w

/-- `conv_net% n` elaborates to the Beneš network converting base-3 trace sets on rings of size
`n` to the packed layout. -/
syntax (name := convNetStx) "conv_net%" num : term

/-- Elaborator for `conv_net%`. -/
@[term_elab convNetStx] meta def elabConvNet : TermElab := fun stx _ => do
  let n := stx[1].isNatLit?.getD 0
  let m := 3 ^ (n - 1)
  let mut L := 1
  while 2 ^ L < m do L := L + 1
  let masks := route L (convPerm n L)
  let N := 2 ^ L
  let pairT := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Nat) (mkConst ``Nat)
  let mut e := mkApp (mkConst ``List.nil [0]) pairT
  for s' in [0:2 * L - 1] do
    let s := 2 * L - 2 - s'
    let d := if s < L then s else 2 * L - 2 - s
    let pr := mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``Nat) (mkConst ``Nat)
      (bitsToExpr masks (s * N) ((s + 1) * N)) (mkRawNatLit (2 ^ (L - 1 - d)))
    e := mkApp3 (mkConst ``List.cons [0]) pairT pr e
  return e

end ConvNetMeta

end MetaMathlibExt.FourColor
