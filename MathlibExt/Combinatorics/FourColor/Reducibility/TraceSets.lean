/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.FourColor.Reducibility.Trace3
public import MathlibExt.Combinatorics.FourColor.CpTraces

/-!
# The traces of base-3 trace sets

The sets of ring traces represented by the base-3 bitsets of `Trace3`, to be compared with the
trace sets of construction programs (`progTraces`).

## Main definitions

* `MetaMathlibExt.FourColor.Trace3.ofDigit`, `MetaMathlibExt.FourColor.Trace3.decode`,
  `MetaMathlibExt.FourColor.Trace3.St.traces`: the traces represented by a base-3 trace set.
* `MetaMathlibExt.FourColor.Trace3.decodeB`, `MetaMathlibExt.FourColor.Trace3.tracesB`: the
  traces represented by a bitset over the base-3 indices of the first `n - 1` positions.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

open Color EdgePerm

namespace Trace3

/-- **Colour of a digit**: `0 ↦ c1`, `1 ↦ c2`, `2 ↦ c3` (and `c0` otherwise). -/
def ofDigit : ℕ → Color
  | 0 => c1
  | 1 => c2
  | 2 => c3
  | _ => c0

/-- **Decoding a base-3 index**: the trace whose position `j` has the colour of digit `pi[j]` of
`i`, `decode pi i = pi.map fun q => ofDigit ((i / 3 ^ q) % 3)`. -/
def decode (pi : List ℕ) (i : ℕ) : Colseq := pi.map fun q => ofDigit ((i / 3 ^ q) % 3)

/-- **The traces of a base-3 trace set**: `decode s.pi i` for the indices `i < 3 ^ s.D` whose bit
is set in `s.vec`. -/
def St.traces (s : St) : Set Colseq :=
  {et | ∃ i < 3 ^ s.D, s.vec.testBit i ∧ et = decode s.pi i}

/-- **Decoding a shortened base-3 index**: the trace of length `n` whose first `n - 1` colours
are the digits of `t` and whose last colour is their sum,
`decodeB n t = let l := decode (range (n - 1)) t; l ++ [sumt l]`. -/
def decodeB (n t : ℕ) : Colseq :=
  let l := decode (List.range (n - 1)) t
  l ++ [sumt l]

/-- **The traces of a shortened bitset**: `decodeB n t` for the indices `t < 3 ^ (n - 1)` whose
bit is set in `v` and whose decoded last colour is not `c0`. -/
def tracesB (n v : ℕ) : Set Colseq :=
  {et | ∃ t < 3 ^ (n - 1), v.testBit t ∧ sumt (decode (List.range (n - 1)) t) ≠ c0 ∧
    et = decodeB n t}

end Trace3

end MetaMathlibExt.FourColor
