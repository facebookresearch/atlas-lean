/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.BinReg.Compile.Code
public import CSLibExt.Computability.Complexity.BinReg.Compile.Prims
public import CSLibExt.Computability.Complexity.Host
public import Mathlib.Tactic.DeriveFintype

/-!
# The multi-stack machine of a flat binary register program

A `TM2` component (`Host.Comp`) running flat code `G : ℕ → Option (Ins R)` with `N + 1`
addresses. Every stack holds bits and the state is one bit.

* Stacks: one stack `reg i` per register (its bits, least significant on top), the operand
  stacks `A` and `B`, the scratch stack `T`, the input stack `X` and the output stack `O`.
* Input (`inp1`–`inp3`): move the raw input bits from `X` to the input register through `T`,
  adding a final `true` when the input ends in `false` (`inRep`).
* Instruction at address `pc` (labels carrying `pc`): copy the first operand register onto `A`
  and the second onto `B` through `T` (`cpA1`, `cpA2`, `cpB1`, `cpB2`), run the operation's
  transducer from `A` and `B` onto `T` (`tr pc q`); for a statement, clear the target register
  (`clr`) and move `T` onto it (`mv`) or, when the transducer rejects (truncated subtraction
  below zero), drain `T` (`drT`), and go to the successor address; for a condition, jump on the
  transducer's final Boolean. An address without an instruction halts the program: it goes to
  `out`.
* Output (`out`): scan the output register for a set bit and push the answer onto `O`; then
  `done`.
-/

@[expose] public section

namespace Cslib.Complexity.BinReg.Compile

open Turing Function MetaMathlibExt.TM2Program

/-- **Stacks of the register machine.** One stack per register, the operand stacks `A` and `B`,
the scratch stack `T`, the input stack `X` and the output stack `O`. -/
inductive Stk (R : ℕ)
  | reg (i : Fin R)
  | A | B | T | X | O
  deriving DecidableEq

/-- **All stacks, listed.** -/
def Stk.all (R : ℕ) : List (Stk R) := .X :: .O :: .A :: .B :: .T :: (List.finRange R).map .reg

/-- **No stack is listed twice.** -/
theorem Stk.all_nodup (R : ℕ) : (Stk.all R).Nodup := by
  have h : ((List.finRange R).map Stk.reg).Nodup :=
    (List.nodup_finRange R).map fun _ _ h => Stk.reg.inj h
  simp [Stk.all, h]

/-- **Every stack is listed.** -/
theorem Stk.mem_all {R : ℕ} (k : Stk R) : k ∈ Stk.all R := by
  cases k <;> simp [Stk.all]

/-- **Finitely many stacks.** -/
instance (R : ℕ) : Fintype (Stk R) := Fintype.ofList (Stk.all R) Stk.mem_all

/-- **Labels of the register machine.** Three input labels, the labels of the instruction at
each address `pc ≤ N` (with the transducer state for `tr` and the transducer's final Boolean for
`clr`), the output label and the final label. -/
inductive Lab (N : ℕ)
  | inp1 | inp2 | inp3
  | cpA1 (pc : Fin (N + 1)) | cpA2 (pc : Fin (N + 1)) | cpB1 (pc : Fin (N + 1))
  | cpB2 (pc : Fin (N + 1)) | tr (pc : Fin (N + 1)) (q : Q) | clr (pc : Fin (N + 1)) (r : Bool)
  | mv (pc : Fin (N + 1)) | drT (pc : Fin (N + 1))
  | out | done
  deriving DecidableEq, Fintype

variable {R : ℕ} (N : ℕ)

/-- **Addresses as labels.** An address, cut off at `N`. -/
def toPc (n : ℕ) : Fin (N + 1) := ⟨min n N, by omega⟩

/-- **Addresses up to `N` are kept.** -/
theorem toPc_val {n : ℕ} (h : n ≤ N) : (toPc N n).val = n := by simp [toPc, h]

variable {N}

/-- **Exit of an instruction's transducer.** A statement clears its target next; a condition
jumps to its first target on `true` and its second on `false`. -/
def exitL (pc : Fin (N + 1)) : Ins R → Bool → Lab N
  | .prim .., r => .clr pc r
  | .cond _ _ _ tt ff, r => .cpA1 (toPc N (if r then tt else ff))

/-- **Marking a decoded input.** If the top of `T` (the last input bit) is `false`, push `true`
onto the input register; then go to `inp3`. -/
def markS (iIn : Fin R) : TM2.Stmt (BΓ (Stk R)) (Lab N) Bool :=
  .peek .T (fun _ o => decide (o = some false)) <| .branch id
    (.push (.reg iIn) (fun _ => true) <| .goto fun _ => .inp3) (.goto fun _ => .inp3)

variable (N)

/-- **Program of the register machine** for flat code `G`, input register `iIn` and output
register `iOut`. -/
def mprog (G : ℕ → Option (Ins R)) (iIn iOut : Fin R) :
    Lab N → TM2.Stmt (BΓ (Stk R)) (Lab N) Bool
  | .inp1 => moveB (Γ := BΓ (Stk R)) .X .T some id .inp1 .inp2
  | .inp2 => markS iIn
  | .inp3 => moveB (Γ := BΓ (Stk R)) .T (.reg iIn) some id .inp3 (.cpA1 (toPc N 0))
  | .cpA1 pc => match G pc.val with
      | none => .goto fun _ => .out
      | some ins => moveB (Γ := BΓ (Stk R)) (.reg ins.j) .T some id (.cpA1 pc) (.cpA2 pc)
  | .cpA2 pc => match G pc.val with
      | none => .halt
      | some ins => move2 .T (.reg ins.j) .A (.cpA2 pc) (.cpB1 pc)
  | .cpB1 pc => match G pc.val with
      | none => .halt
      | some ins => moveB (Γ := BΓ (Stk R)) (.reg ins.k) .T some id (.cpB1 pc) (.cpB2 pc)
  | .cpB2 pc => match G pc.val with
      | none => .halt
      | some ins => move2 .T (.reg ins.k) .B (.cpB2 pc) (.tr pc (start ins.op))
  | .tr pc q => match G pc.val with
      | none => .halt
      | some ins => readAB .A .B (trAct ins.op q .T (exitL pc ins) (Lab.tr pc))
  | .clr pc r => match G pc.val with
      | some (.prim _ i _ _ _) => drain (.reg i) (.clr pc r) (if r then .mv pc else .drT pc)
      | _ => .halt
  | .mv pc => match G pc.val with
      | some (.prim _ i _ _ next) =>
          moveB (Γ := BΓ (Stk R)) .T (.reg i) some id (.mv pc) (.cpA1 (toPc N next))
      | _ => .halt
  | .drT pc => match G pc.val with
      | some (.prim _ _ _ _ next) => drain .T (.drT pc) (.cpA1 (toPc N next))
      | _ => .halt
  | .out => scanS (.reg iOut) .O .out .done
  | .done => .halt

/-- **The register machine as a component.** The component for the decider host: the stacks,
alphabets, labels and program above. -/
def comp (G : ℕ → Option (Ins R)) (iIn iOut : Fin R) : Host.Comp where
  K := Stk R
  Γ := BΓ (Stk R)
  L := Lab N
  prog := mprog N G iIn iOut
  ks := Stk.all R
  ks_nodup := Stk.all_nodup R
  mem_ks := Stk.mem_all

end Cslib.Complexity.BinReg.Compile
