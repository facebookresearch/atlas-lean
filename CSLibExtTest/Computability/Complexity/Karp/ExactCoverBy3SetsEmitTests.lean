/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Karp.ExactCoverBy3SetsEmit
public meta import CSLibExt.Computability.Complexity.Karp.ExactCoverBy3SetsEmit

/-! Tests for the exact-cover emitter machine. -/

namespace Cslib.Complexity.Karp.EmitX3C.Tests

open Turing Cslib.CookLevin Cslib.Complexity.SatVerifier Cslib.Logic.LegacyPL
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.Complexity.NPComplete.ExactCoverBy3Sets

/-- Step a `TM2` program, with fuel, until the next step would halt; return the last
configuration with a label and the number of steps taken. -/
private def runF {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (M : Λ → TM2.Stmt Γ Λ σ) : ℕ → ℕ → TM2.Cfg Γ Λ σ → TM2.Cfg Γ Λ σ × ℕ
  | 0, n, c => (c, n)
  | f + 1, n, c => match TM2.step M c with
    | some c' => if c'.l.isSome then runF M f (n + 1) c' else (c, n)
    | none => (c, n)

/-- The reversed tokens of `φ` on the token stack, `o` on the output stack, nothing else. -/
private def init (φ : CNF) (o : List Bool) : (k : K) → List (Γ k)
  | .T => (toks φ).reverse
  | .O => o
  | .F => [] | .G => [] | .E => [] | .A => [] | .X => [] | .Y => [] | .Lc => [] | .Mc => []
  | .Wc => [] | .Wd => [] | .Ow => [] | .Od => [] | .Oc => [] | .Cc => [] | .Nx => [] | .P => []
  | .R => [] | .Fb => [] | .V => [] | .H => [] | .Bt => [] | .Tmp => []

/-- Run the emitter on `φ` from its start label with `o` already on the output stack; report the
final label, the output stack and the step count. -/
private def emitOut (φ : CNF) (o : List Bool := []) : Option Lab × List Bool × ℕ :=
  let r := runF prog 2000000 0 ⟨some (.v .start), false, init φ o⟩
  (r.1.l, r.1.stk .O, r.2)

/-- The emitter halts at `done` with `gX φ` on the output stack, within the step bound of
`run`. -/
private def check (φ : CNF) : Bool :=
  let r := emitOut φ
  r.1 == some (.q .done) && r.2.1 == gX φ &&
    decide (r.2.2 ≤ 400 * ((toks φ).length + 1) ^ 3)

-- The empty formula writes the fixed yes-instance; an empty clause and a clause of four
-- literals write the fixed no-instance.
#guard check [] && (emitOut []).2.1 == bitEncode ((1, [[0, 1, 2]]) : ExactCoverBy3SetsInstance)
#guard check [[]] && (emitOut [[]]).2.1 ==
  bitEncode ((2, [[0, 1, 2], [0, 3, 4], [1, 3, 5]]) : ExactCoverBy3SetsInstance)
#guard check [[(1, true), (2, false), (3, true), (4, false)]]
#guard (emitOut [[(1, true), (2, false), (3, true), (4, false)]]).2.1 == bitEncode noX3C
#guard (emitOut [[(1, true)], [], [(2, true)]]).2.1 == bitEncode noX3C

-- One literal; variable `0`, whose name is empty; a huge name.
#guard check [[(1, true)]] && (emitOut [[(1, true)]]).2.1 ==
  bitEncode ((2, [[0, 2, 5], [0, 2, 4], [1, 3, 5]]) : ExactCoverBy3SetsInstance)
#guard check [[(0, false)]] && (emitOut [[(0, false)]]).2.1 ==
  bitEncode ((2, [[0, 2, 5], [0, 2, 4], [1, 3, 4]]) : ExactCoverBy3SetsInstance)
#guard check [[(2 ^ 40, true)]] && (emitOut [[(2 ^ 40, true)]]).2.1 ==
  bitEncode ((2, [[0, 2, 5], [0, 2, 4], [1, 3, 5]]) : ExactCoverBy3SetsInstance)

-- A variable shared by two clauses: the next occurrence of the last one wraps around.
#guard check [[(1, true)], [(1, false)]] && (emitOut [[(1, true)], [(1, false)]]).2.1 ==
  bitEncode ((4, [[0, 4, 9], [1, 4, 8], [2, 6, 9], [1, 5, 11], [0, 5, 10], [3, 7, 10]]) :
    ExactCoverBy3SetsInstance)

-- A variable repeated in one clause, with the filler triples of one filler.
#guard check [[(2, true), (2, false)]] && (emitOut [[(2, true), (2, false)]]).2.1 ==
  bitEncode ((4, [[0, 4, 9], [1, 4, 8], [2, 6, 9], [1, 5, 11], [0, 5, 10], [2, 6, 10],
    [3, 7, 8], [3, 7, 9], [3, 7, 10], [3, 7, 11]]) : ExactCoverBy3SetsInstance)

-- Names sharing a prefix of bits, three clauses and cycles of lengths two and one.
#guard check [[(5, true), (1, false)], [(5, false), (13, true)], [(1, true)]]
#guard check [[(2 ^ 40, true)], [(2 ^ 40, false), (7, true)]]

-- The output is pushed onto whatever the output stack already holds.
#guard (emitOut [[(1, true)]] [true, false]).2.1 == gX [[(1, true)]] ++ [true, false]

end Cslib.Complexity.Karp.EmitX3C.Tests
