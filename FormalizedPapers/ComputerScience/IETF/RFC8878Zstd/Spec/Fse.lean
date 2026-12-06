/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC8878Zstd.Bytes

/-!
# RFC 8878 §4.1.1: FSE table descriptions

An executable reading of the FSE table description (§4.1.1): the accuracy log, the
variable-width probability values, the "less than 1" probability, zero-repeat flags, and the
termination rule; then the decoding-table construction (symbol spread, Number_of_Bits and
Baseline). The bitstream is read forward, little-endian; a read past the end of the supplied
buffer is an error.
-/

namespace Rfc8878Zstd.Spec

/-- A decoded FSE distribution: `probs[s]` is the probability of symbol `s`, with `-1` the
"less than 1" probability. `bitsUsed` counts the bits consumed (the description occupies
`(bitsUsed + 7) / 8` bytes). -/
structure NCount where
  /-- `Accuracy_Log`. -/
  accuracyLog : Nat
  /-- The decoded probabilities, `-1` for "less than 1". -/
  probs : List Int
  /-- The bits the description occupies. -/
  bitsUsed : Nat
  deriving DecidableEq, Repr

/-- How many probability points a probability takes: "For the purpose of calculating total
allocated probability points, it counts as 1." -/
def points (p : Int) : Nat := if p = -1 then 1 else p.toNat

/-- §4.1.1, Table 20: decode one value when `remaining` probability points are left. The value
ranges over `0 .. remaining + 1`, so `nbBits` bits are needed; the first `low` codes of the
lower half use one bit fewer. Returns the value and the bits it used. -/
def decodeValue (b : Bytes) (pos remaining : Nat) : Nat × Nat :=
  let maxValue := remaining + 1
  let nbBits := bitLength maxValue
  let low := 2 ^ nbBits - 1 - maxValue
  let v := bits b pos nbBits
  let half := 2 ^ (nbBits - 1)
  if v % half < low then (v % half, nbBits - 1)
  else if v < half then (v, nbBits)
  else (v - low, nbBits)

/-- Zero-repeat flags after a zero probability: 2-bit counts, continuing while the count is 3.
Returns the new bit position, symbol count and probabilities (the count never decreases), or
`none` when a zero would go past `maxSymbol` or the bits run out. -/
def zeroRepeats (b : Bytes) (maxSymbol : Nat) (pos symbol : Nat) (acc : List Int) :
    Option {r : Nat × Nat × List Int // symbol ≤ r.2.1} :=
  if 8 * b.length < pos + 2 then none
  else
    let r := bits b pos 2
    if maxSymbol + 1 < symbol + r then none
    else
      let acc := acc ++ List.replicate r 0
      if r = 3 then
        match zeroRepeats b maxSymbol (pos + 2) (symbol + 3) acc with
        | none => none
        | some ⟨res, h⟩ => some ⟨res, by omega⟩
      else some ⟨(pos + 2, symbol + r, acc), by simp⟩
termination_by maxSymbol + 2 - symbol

/-- The probability loop. `remaining` counts the points still to distribute; decoding stops
when it reaches 0 ("When the last symbol reaches a cumulated total of (1 << Accuracy_Log),
decoding is complete"). The loop never decodes a symbol past `maxSymbol`; the checks on the
decoded symbols are in `decodeNCountWithin` and `decodeNCount`. -/
def probLoop (b : Bytes) (maxSymbol : Nat) (pos remaining symbol : Nat) (acc : List Int) :
    Option (Nat × List Int) :=
  if remaining = 0 then some (pos, acc)
  else if maxSymbol < symbol then none
  else
    let (v, used) := decodeValue b pos remaining
    if 8 * b.length < pos + used then none
    else
      let p : Int := (v : Int) - 1
      if remaining < points p then none
      else
        let acc := acc ++ [p]
        let pos := pos + used
        let remaining := remaining - points p
        if p = 0 then
          match zeroRepeats b maxSymbol pos (symbol + 1) acc with
          | none => none
          | some ⟨(pos', symbol', acc'), _hs⟩ => probLoop b maxSymbol pos' remaining symbol' acc'
        else probLoop b maxSymbol pos remaining (symbol + 1) acc
termination_by maxSymbol + 2 - symbol
decreasing_by
  · have h' : symbol + 1 ≤ symbol' := _hs
    omega
  · omega

/-- §4.1.1: the probability loop of an FSE table description, before the checks on the decoded
distribution. `Accuracy_Log = low4bits + 5` must not exceed `maxLog` (the context's maximum);
`maxSymbol` bounds the symbols the loop may decode. -/
def decodeNCountRaw (b : Bytes) (maxSymbol maxLog : Nat) : Option NCount :=
  if 8 * b.length < 4 then none
  else
    let al := bits b 0 4 + 5
    if maxLog < al then none
    else
      match probLoop b maxSymbol 4 (2 ^ al) 0 [] with
      | none => none
      | some (pos, probs) => some { accuracyLog := al, probs, bitsUsed := pos }

/-- The number of symbols with a nonzero probability ("less than 1" included). -/
def nonzeroCount (probs : List Int) : Nat := (probs.filter (fun p => decide (p ≠ 0))).length

/-- §4.1.1, the primary reading: the context's expected number of symbols bounds the symbols
the description may cover (descriptions stop at the last present symbol), as the reference
decoder reads it. The raw decoding must give "two or more symbols with nonzero probability", and
at most 256 symbols, since the expected number "never exceeds 256" in either reading. -/
def decodeNCountWithin (b : Bytes) (maxSymbol maxLog : Nat) : Option NCount :=
  match decodeNCountRaw b maxSymbol maxLog with
  | none => none
  | some n => if 2 ≤ nonzeroCount n.probs ∧ n.probs.length ≤ 256 then some n else none

/-- §4.1.1, an alternative strict reading of "If the number of symbols decoded is not equal to
the expected, the header should be considered corrupt": the description must cover exactly the
context's symbol count. The text does not settle which reading is meant; the reference
decoder does not use this one. `expected` "never exceeds 256"; above that nothing decodes,
and `expected = 0` decodes nothing either, since every description has at least one symbol. -/
def decodeNCount (b : Bytes) (expected maxLog : Nat) : Option NCount :=
  if 256 < expected then none
  else
    match decodeNCountWithin b (expected - 1) maxLog with
    | none => none
    | some n => if n.probs.length = expected then some n else none

/-- "The bitstream consumes a round number of bytes." -/
def NCount.bytesUsed (n : NCount) : Nat := (n.bitsUsed + 7) / 8

/-- The total of the probability points of a distribution. -/
def totalPoints (probs : List Int) : Nat := (probs.map points).foldr (· + ·) 0

/-! ## The decoding table (§4.1.1, "The distribution of normalized probabilities is enough
to create a unique decoding table") -/

/-- One decoding-table cell: the symbol, `Number_of_Bits` and `Baseline`. -/
structure Cell where
  /-- The decoded symbol. -/
  symbol : Nat
  /-- `Number_of_Bits`. -/
  nbBits : Nat
  /-- `Baseline`. -/
  baseline : Nat
  deriving DecidableEq, Repr

/-- The spread step: `position += (tableSize >> 1) + (tableSize >> 3) + 3`. -/
def spreadStep (tableSize : Nat) : Nat := tableSize / 2 + tableSize / 8 + 3

/-- Next free position at or after one step, skipping cells at or above `high` (those hold
"less than 1" symbols). At most `tableSize` steps are tried. -/
def nextFree (tableSize high pos : Nat) : Nat → Nat
  | 0 => pos
  | fuel + 1 =>
    let p := (pos + spreadStep tableSize) % tableSize
    if p < high then p else nextFree tableSize high p fuel

/-- Place `count` copies of `symbol` from `pos`, returning the table and the next position. -/
def placeSymbol (tableSize high : Nat) (symbol : Nat) :
    Nat → List Nat × Nat → List Nat × Nat
  | 0, st => st
  | n + 1, (table, pos) =>
    placeSymbol tableSize high symbol n
      (table.set pos symbol, nextFree tableSize high pos tableSize)

/-- The symbol of every state: "less than 1" symbols take single cells from the end of the
table, in natural order; the others are spread in natural order from position 0. -/
def spreadSymbols (probs : List Int) (accuracyLog : Nat) : List Nat :=
  let size := 2 ^ accuracyLog
  let lessThanOne := (List.range probs.length).filter (fun s => probs.getD s 0 = -1)
  let high := size - lessThanOne.length
  let table0 := (List.range size).map (fun _ => 0)
  -- symbols with probability -1 at positions size-1, size-2, ... in natural order
  let table1 := (lessThanOne.zip (List.range lessThanOne.length)).foldl
    (fun t (s, i) => t.set (size - 1 - i) s) table0
  let (table2, _) := (List.range probs.length).foldl
    (fun st s =>
      let p := probs.getD s 0
      if 0 < p then placeSymbol size high s p.toNat st else st)
    (table1, 0)
  table2

/-- `Number_of_Bits` and `Baseline` per state: the states of a symbol in natural order get
consecutive "next state" counters starting at the symbol's point count; a counter `x` needs
`accuracyLog - ⌊log₂ x⌋` bits and its baseline is `(x << nbBits) - tableSize`. -/
def buildTable (probs : List Int) (accuracyLog : Nat) : List Cell :=
  let size := 2 ^ accuracyLog
  let syms := spreadSymbols probs accuracyLog
  let rec /-- The cells for the remaining states, with each symbol's next counter. -/
    go : List Nat → List Nat → List Cell
    | [], _ => []
    | s :: rest, counters =>
      let x := counters.getD s 1
      let nb := accuracyLog - Nat.log2 x
      { symbol := s, nbBits := nb, baseline := x * 2 ^ nb - size } ::
        go rest (counters.set s (x + 1))
  go syms (probs.map points)

end Rfc8878Zstd.Spec
