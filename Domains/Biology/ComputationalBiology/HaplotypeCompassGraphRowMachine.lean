/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.HaplotypeCompassGraphColorGadget
public import MathlibExt.Computability.TuringMachine.Program

/-! # A finite-state printer for two-covered-site fragment rows

The primary stacks hold the width and the two SNP positions in unary. The printer copies
these counters and visits the columns in order. A false marker distinguishes a position
already visited from a position reached at the current column. Every cell is one of the
three existing SNP codes. Its block includes the two surrounding frames of the canonical
list-of-rows encoding, but not the final delimiter of that list.

The output accumulator is read in reverse. With scratch stacks initially empty, printing a
row appends its canonical fragment chunk to the accumulator and restores the three primary
counters.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.HaplotypeCompassGraph.ColorGadget.EmitRow

open Turing MetaMathlibExt.TM2Program MetaMathlibExt.BitstringEncoding

/-- Primary counters `W,L,R`, copy scratch `T`, working counters `A,B,C`, and output `Z`.
The working position counters also use a false marker after their position has been visited. -/
inductive K
  | W | L | R | T | A | B | C | Z
  deriving DecidableEq

instance : Fintype K := ⟨{.W, .L, .R, .T, .A, .B, .C, .Z}, by
  intro k
  cases k <;> simp⟩

/-- All row-printer alphabets are Boolean. Counter stacks use true units; working positions
use a false passed marker. Output `Z` holds canonical encoding bits, not counter markers. -/
abbrev Γ (_ : K) : Type := Bool

/-- The row printer has finitely many labels. The right-position label remembers whether
this column hits the left position, and the write label carries one of the three SNP codes. -/
inductive Lab
  | copyL | restoreL | copyR | restoreR | copyW | restoreW
  | column | left | right (hitLeft : Bool) | write (code : Fin 3)
  | cleanA | cleanB | finish | done
  deriving DecidableEq

instance : Fintype Lab :=
  ⟨{.copyL, .restoreL, .copyR, .restoreR, .copyW, .restoreW, .column, .left,
      .cleanA, .cleanB, .finish, .done} ∪
    Finset.univ.image Lab.right ∪ Finset.univ.image Lab.write, by
    intro l
    cases l <;> simp⟩

/-- A cell's canonical natural-number frame, with the two enclosing row/list frames applied
without their final delimiters. Only the existing SNP codes `0,1,2` can be passed to the printer. -/
def cellBits (code : Fin 3) : List Bool :=
  (delimit (bitEncode code.val)).flatMap fun b => [true, true, true, b]

/-- The part of a canonical list-of-rows payload contributed by one row. The final delimiter
of the enclosing list is emitted once, after all rows. -/
def rowChunk (width : ℕ) (e : PhaseConstraint) : List Bool :=
  (delimit (bitEncode (constraintRow width e))).flatMap fun b => [true, b]

/-- The concrete finite-state row printer. It copies and restores its primary unary counters,
then decrements the width copy once per column. Position counters are decremented until they
are empty, at which point the cell is printed and a false marker prevents a second hit.
Left-position precedence matches `constraintRow`, even when the two positions coincide. -/
def prog (same : Bool) : Lab → TM2.Stmt Γ Lab Bool
  | .copyL => xfer .L [⟨.A, true⟩, ⟨.T, true⟩] .copyL .restoreL
  | .restoreL => xfer .T [⟨.L, true⟩] .restoreL .copyR
  | .copyR => xfer .R [⟨.B, true⟩, ⟨.T, true⟩] .copyR .restoreR
  | .restoreR => xfer .T [⟨.R, true⟩] .restoreR .copyW
  | .copyW => xfer .W [⟨.C, true⟩, ⟨.T, true⟩] .copyW .restoreW
  | .restoreW => xfer .T [⟨.W, true⟩] .restoreW .column
  | .column => decr .C .cleanA .left
  | .left =>
      .peek .A (fun _ o => o.isNone) <| .branch id
        (.push .A (fun _ => false) (.goto fun _ => .right true))
        (.peek .A (fun _ o => o.getD false) <| .branch id
          (.pop .A (fun v _ => v) (.goto fun _ => .right false))
          (.goto fun _ => .right false))
  | .right hitLeft =>
      .peek .B (fun _ o => o.isNone) <| .branch id
        (.push .B (fun _ => false) (.goto fun _ =>
          .write (if hitLeft then 0 else if same then 0 else 1)))
        (.peek .B (fun _ o => o.getD false) <| .branch id
          (.pop .B (fun v _ => v) (.goto fun _ => .write (if hitLeft then 0 else 2)))
          (.goto fun _ => .write (if hitLeft then 0 else 2)))
  | .write code => emit .Z (cellBits code) .column
  | .cleanA => decr .A .cleanB .cleanA
  | .cleanB => decr .B .finish .cleanB
  | .finish => emit .Z [true, false] .done
  | .done => .halt

end Domains.Biology.ComputationalBiology.HaplotypeCompassGraph.ColorGadget.EmitRow
