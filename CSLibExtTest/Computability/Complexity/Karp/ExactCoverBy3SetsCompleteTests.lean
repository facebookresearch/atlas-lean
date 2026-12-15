/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Karp.ExactCoverBy3SetsComplete
public meta import CSLibExt.Computability.Complexity.Karp.ExactCoverBy3SetsComplete

/-! Tests for the composed EXACT COVER BY 3-SETS reduction machine: the SAT tokenizer followed by
`EmitX3C.emitter`. -/

namespace Cslib.Complexity.Karp.ExactCoverBy3SetsCompleteTests

open Turing Cslib.CookLevin Cslib.Logic.LegacyPL MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.Complexity.NPComplete.ExactCoverBy3Sets

/-- Step a `TM2` program, with fuel, until the next step would halt; return the last
configuration with a label and the number of steps taken. -/
private def runF {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (M : Λ → TM2.Stmt Γ Λ σ) : ℕ → ℕ → TM2.Cfg Γ Λ σ → TM2.Cfg Γ Λ σ × ℕ
  | 0, n, c => (c, n)
  | f + 1, n, c => match TM2.step M c with
    | some c' => if c'.l.isSome then runF M f (n + 1) c' else (c, n)
    | none => (c, n)

/-- Run `TokThen.prog EmitX3C.emitter` on `x` and report its output stack, decoded to booleans,
and whether it ended at `fin` within the bound of `TokThen.run`. -/
private def runOut (x : List Bool) : List Bool × Bool :=
  let E := EmitX3C.emitter
  let r := runF (TokThen.prog E) 4000000 0 ⟨some (TokThen.start E), false, TokThen.init E x⟩
  ((r.1.stk (.inr E.cO)).map E.eO,
    (match r.1.l with | some (.inr (.inr true)) => true | _ => false) &&
      decide (r.2 ≤ 2 * x.length + 3 + E.B x.length))

/-- The composed machine computes `reduceX3C x` within its bound. -/
private def check (x : List Bool) : Bool :=
  let r := runOut x
  r.2 && r.1 == reduceX3C x

-- Decodable inputs: the empty formula, an empty clause, one literal, a shared variable,
-- a repeated variable, and a clause of four literals.
#guard check (encodeCNF []) && (runOut (encodeCNF [])).1 == bitEncode yesX3C
#guard check (encodeCNF [[]]) && (runOut (encodeCNF [[]])).1 == bitEncode noX3C
#guard check (encodeCNF [[(1, true)]]) && (runOut (encodeCNF [[(1, true)]])).1 ==
  bitEncode ((2, [[0, 2, 5], [0, 2, 4], [1, 3, 5]]) : ExactCoverBy3SetsInstance)
#guard check (encodeCNF [[(1, true)], [(1, false)]])
#guard check (encodeCNF [[(2, true), (2, false)]])
#guard check (encodeCNF [[(1, true), (2, false), (3, true), (4, false)]]) &&
  (runOut (encodeCNF [[(1, true), (2, false), (3, true), (4, false)]])).1 == bitEncode noX3C
-- Undecodable inputs write the fixed no-instance.
#guard check [true] && (runOut [true]).1 == bitEncode noX3C
#guard check [false, true, true] && (runOut [false, true, true]).1 == bitEncode noX3C

-- The assembled statements: polynomial time, the reduction from 3SAT, NP-hardness, and the
-- reduction from SAT through 3SAT.
example : IsPolyTime reduceX3C := isPolyTime_reduceX3C
example : PolyManyOneRed sat3Dec exactCoverBy3SetsDec := sat3Dec_polyManyOneRed_exactCoverBy3SetsDec
example : ∀ L ∈ NP, PolyManyOneRed L exactCoverBy3SetsDec := exactCoverBy3SetsDec_npHard
example : PolyManyOneRed satDec exactCoverBy3SetsDec := satDec_polyManyOneRed_exactCoverBy3Sets
example : PolyManyOneRed satDec exactCoverBy3SetsDec :=
  Cslib.Complexity.PolyManyOneRed.trans satDec_polyManyOneRed_sat3Dec
    sat3Dec_polyManyOneRed_exactCoverBy3SetsDec
-- The composed map on a raw word: SAT to 3SAT, then 3SAT to exact cover, decides as SAT does.
example (x : List Bool) : exactCoverBy3SetsDec (reduceX3C (reduce3 x)) = satDec x := by
  rw [exactCoverBy3SetsDec_reduceX3C, satDec_eq_sat3Dec_reduce3]

end Cslib.Complexity.Karp.ExactCoverBy3SetsCompleteTests
