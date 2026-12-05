/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Karp.BinaryCspEmit
public meta import CSLibExt.Computability.Complexity.Karp.BinaryCspEmit

/-! Tests for the 3-COLOR → BINARY CONSTRAINT SATISFACTION component machine and its layout. -/

namespace Cslib.Complexity.Karp.EmitCsp.Tests

open Turing Cslib.Complexity.SatVerifier MetaMathlibExt.BitstringEncoding

/-- Step a `TM2` program, with fuel, until the next step would halt; return the last
configuration with a label and the number of steps taken. -/
private def runF {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (M : Λ → TM2.Stmt Γ Λ σ) : ℕ → ℕ → TM2.Cfg Γ Λ σ → TM2.Cfg Γ Λ σ × ℕ
  | 0, t, c => (c, t)
  | n + 1, t, c => match TM2.step M c with
    | some c' => if c'.l.isSome then runF M n (t + 1) c' else (c, t)
    | none => (c, t)

/-- The initial stacks: `x` on `X` as input bits, every other stack empty. -/
private def init (x : List Bool) : ∀ k, List (Γ k)
  | .X => x.map Sym.bit
  | _ => []

/-- Run `prog` on `x` from `start`. -/
private def go (x : List Bool) : TM2.Cfg Γ Lab Bool × ℕ :=
  runF prog 200000 0 ⟨some start, false, init x⟩

/-- The run halts at `done`, within the bound of `run`, with `reduceCsp x` on `O`. -/
private def ok (x : List Bool) : Bool :=
  let (c, t) := go x
  c.l == some .done && t ≤ 1000 * (x.length + 1) && (c.stk .O : List Bool) == reduceCsp x

/-- A string of `0`s and `1`s read as bits. -/
private def bitsOf (s : String) : List Bool := s.toList.map (· == '1')

/-- The triangle `0 - 1 - 2`. -/
private def triIn : List Bool := encodeE 3 [(0, 1), (1, 2), (2, 0)]

/-- The image of the triangle, pinned bit by bit (`1` is true). -/
private def triOut : List Bool := bitsOf <|
  "11101111111111101111111011111111111010111011111111111011111110111111111110101110" ++
  "11111111111011111110111111111110100101111101110111110111011101111101111111111101" ++
  "01111111111101110111110111111101111111111101011111110111111111110111110011111011" ++
  "10111110111011111011101110111110111111111110101111111111101110111110111111101111" ++
  "11111110101111111011111111111011111001110111110101110111110111011101111101111111" ++
  "111101011111111111011101111101111111011111111111010111111101111111111101111100"

/-- The complete graph on four vertices. -/
private def k4In : List Bool := encodeE 4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

/-- An instance with multi-bit, non-palindromic endpoints (`2, 4, 6, 8`) and a loop. -/
private def asymIn : List Bool := encodeE 9 [(8, 5), (0, 7), (4, 4), (2, 6)]

-- Layout: the 38-bit domain block, the relation lengths, the infeasible instance, bit order.
#guard colBlk = bitsOf "11101111111111101111111011111111111010"
#guard colBlk.length = 38
#guard (relBits true).length = 27
#guard (relBits false).length = 54
#guard relBits true = bitEncode cspEq
#guard relBits false = bitEncode cspNe
#guard bitEncode noCsp = [true, false, false]
#guard bitEncode (6 : ℕ) = [false, true, true]
-- Exact image lengths: triangle, K4, a loop, `n = 5` and `n = 0` with no edges, `asymIn`.
#guard triOut.length = 478
#guard reduceCsp triIn = triOut
#guard k4In.length = 35
#guard (reduceCsp k4In).length = 891
#guard (reduceCsp (encodeE 1 [(0, 0)])).length = 98
#guard (reduceCsp (encodeE 5 [])).length = 191
#guard (reduceCsp (encodeE 0 [])).length = 1
#guard asymIn.length = 54
#guard (reduceCsp asymIn).length = 825

-- The triangle: the run writes the pinned 478-bit image.
#guard ok triIn
#guard (go triIn).1.stk .O = triOut
-- Loops (`u = v`, equal colors), including `u = v = 0` with an empty binary number.
#guard ok (encodeE 1 [(0, 0)])
#guard (go (encodeE 1 [(0, 0)])).1.stk .O = bitEncode (cspOfGraph 1 [(0, 0)])
#guard ok (encodeE 3 [(2, 2)])
-- An endpoint out of range: the machine does not check ranges.
#guard ok (encodeE 2 [(0, 2)])
#guard (go (encodeE 2 [(0, 2)])).1.stk .O = bitEncode (cspOfGraph 2 [(0, 2)])
-- No edges: `n = 0` and `n = 5` (the domain blocks only).
#guard ok (encodeE 0 [])
#guard (go (encodeE 0 [])).1.stk .O = [false]
#guard ok (encodeE 5 [])
#guard (go (encodeE 5 [])).1.stk .O = MetaMathlibExt.TM2Program.rep colBlk 5 ++ [false]
-- K4 and the asymmetric instance: edge order and bit order of every number.
#guard ok k4In
#guard (go k4In).1.stk .O =
  bitEncode (cspOfGraph 4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)])
#guard ok asymIn
#guard (go asymIn).1.stk .O = bitEncode (cspOfGraph 9 [(8, 5), (0, 7), (4, 4), (2, 6)])

-- Malformed: `X` ends inside `n`, inside an endpoint, or after an unpaired endpoint.
#guard [[], [true], [true, true], [false, true], encodeE 2 [] ++ [true],
    encodeE 2 [] ++ [true, false], encodeE 2 [(0, 1)] ++ [false],
    encodeE 2 [] ++ [false, true]].all fun x =>
  ok x && (go x).1.stk .O == [true, false, false]

/-- Every bit string of length at most `8`. -/
private def shortInputs : List (List Bool) :=
  (List.range 9).flatMap fun n => (List.range (2 ^ n)).map fun m =>
    (List.range n).map fun j => m / 2 ^ j % 2 == 1

-- Sweep: every bit string of length at most `8`.
#guard shortInputs.length = 511
#guard shortInputs.all ok

/-- Every list of at most three pairs with both entries in `{0, 1, 2, 3}`. -/
private def smallEdgeLists : List (List (ℕ × ℕ)) :=
  let ps := (List.range 4).flatMap fun a => (List.range 4).map fun b => (a, b)
  [[]] ++ ps.map (fun p => [p]) ++ ps.flatMap (fun p => ps.map fun q => [p, q]) ++
    ps.flatMap fun p => ps.flatMap fun q => ps.map fun r => [p, q, r]

-- Sweep: graphs on three vertices with at most three edges over endpoints below `4`.
#guard smallEdgeLists.length = 4369
#guard smallEdgeLists.all fun es => ok (encodeE 3 es)

end Cslib.Complexity.Karp.EmitCsp.Tests
