/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Emit.ItemsMachine.Spec
public import CSLibExt.Computability.Complexity.Host
public import Mathlib.Tactic.DeriveFintype

/-!
# The items machine: program

A multi-stack machine over Boolean stacks that computes `itemsMap g`.

1. `rev`, `dup`: the input is copied onto the slot stack `P` (input order kept).
2. `p1`, `p1a`, `p1b`: the input is read in bit pairs, counting the clauses on `M`, the slots of
   the first clause on `V`, and `V + 2 X` on `Kc` for the `X` literal pairs.
3. `fin1`, `mi*`, `mj*`: `Kc` gets its last unit (`k = 2 X + V + 1`), `Rr := m`, `Jr := k - 1`.
4. Rows `r = 0, …, m` (counter `R` counts up, `Rr` down), cells `s = 0, …, V` (counters `S`,
   `Sr`). At each cell the row and column flags are read by peeks, the slot code is popped from
   `P` when `r, s ≥ 1`, and the items of the cell are written: fixed vertices, then ladders,
   whose index runs on `J` (up) and `Jr` (down). Each item writes the unary descriptor code from
   finite control and copies `R`, `S`, `J` in unary. After a row with `r ≥ 1` the clause
   terminator pair is popped from `P`.
5. `fin`: the reversed output buffer is moved onto the output.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Grid.ItemsMachine

open Turing Function MetaMathlibExt.TM2Program

/-- **Stacks of the items machine:** the input `X`, the reversal stack `T`, the slot stack
`P`, the unary counters `M`, `V`, `Kc`, `R`, `Rr`, `S`, `Sr`, `J` and `Jr`, the scratch stack
`Tmp`, the reversed output buffer `Buf` and the output `O`. -/
inductive K | X | T | P | M | V | Kc | R | Rr | S | Sr | J | Jr | Tmp | Buf | O
  deriving DecidableEq

instance : Fintype K where
  elems := ⟨↑[K.X, .T, .P, .M, .V, .Kc, .R, .Rr, .S, .Sr, .J, .Jr, .Tmp, .Buf, .O], by decide⟩
  complete k := by cases k <;> decide

/-- **Stack alphabets:** every stack holds bits. -/
abbrev Γ : K → Type := fun _ => Bool

/-- **Cell context in finite control:** a slot code below $3$, a row-flags code below $4$ and
a column-flags code below $4$. -/
abbrev Ctx := Fin 3 × Fin 4 × Fin 4

/-- **Control labels without parameters:** copying the input (`rev`, `dup`), setting up the
counters (`fin1`, `mi*`, `mj*`), starting a row (`ri*`), reading a cell (`c1`), ending a cell
(`ce`, `cn`), ending a row (`re*`, `rn`, `rinc`), moving the buffer to the output (`fin`) and the
halt (`done`). -/
inductive Base | rev | dup | fin1 | mi1 | mi2 | mj1 | mj2 | mj3 | ri1 | ri2 | ri3 | c1 | ce | cn
  | re1 | re2 | rn | rinc | fin | done
  deriving DecidableEq

instance : Fintype Base :=
  Fintype.ofList [.rev, .dup, .fin1, .mi1, .mi2, .mj1, .mj2, .mj3, .ri1, .ri2, .ri3, .c1, .ce,
    .cn, .re1, .re2, .rn, .rinc, .fin, .done] (by intro x; cases x <;> decide)

/-- **Phases of reading a bit pair** in the counting pass: before its first bit (`head`), after
a first bit `true` (`lit`) and after a first bit `false` (`other`). -/
inductive Ph | head | lit | other
  deriving DecidableEq

instance : Fintype Ph := Fintype.ofList [.head, .lit, .other] (by intro x; cases x <;> decide)

/-- **Item and ladder labels** that carry only a cell context and an offset kind: the start of
an item (`itA`), the ladder step (`ls`, `lj`) and the reset of the ladder counters (`ji*`). -/
inductive ItE | itA | ls | lj | ji0 | ji1 | ji2 | ji3
  deriving DecidableEq

instance : Fintype ItE :=
  Fintype.ofList [.itA, .ls, .lj, .ji0, .ji1, .ji2, .ji3] (by intro x; cases x <;> decide)

/-- **Phases of copying a unary counter** into the buffer: moving it onto the buffer and the
scratch stack (`drain`), moving the scratch copy back (`back`) and writing the closing `false`
(`stop`). -/
inductive Cp | drain | back | stop
  deriving DecidableEq

instance : Fintype Cp := Fintype.ofList [.drain, .back, .stop] (by intro x; cases x <;> decide)

/-- **Labels of the items machine** for `n` offset kinds: the labels without parameters, the
counting pass with its phase and first-clause flag, the cell-reading labels with the flags and
bit read so far, the item and ladder labels with a cell context and an offset kind, the item
label that also carries whether the ladder index is $0$, and the counter-copy labels with
phase, counter, context and kind. -/
inductive Lab (n : ℕ)
  | base (l : Base)
  | pass (ph : Ph) (f : Bool)
  | cellA (b : Bool)
  | cellB (fr : Fin 4) (b : Option Bool)
  | cellC (fr fs : Fin 4) (a : Option Bool)
  | itE (l : ItE) (c : Ctx) (κ : Fin n)
  | itB (c : Ctx) (κ : Fin n) (jz : Bool)
  | cp (ph : Cp) (w : Fin 3) (c : Ctx) (κ : Fin n)
  deriving DecidableEq

/-- **The labels as a sum of finite types:** the bijection sending each constructor of `Lab n`
to the tuple of its arguments in the summand of that constructor, in constructor order. -/
def Lab.equiv (n : ℕ) : Lab n ≃ Base ⊕ (Ph × Bool) ⊕ Bool ⊕ (Fin 4 × Option Bool) ⊕
    (Fin 4 × Fin 4 × Option Bool) ⊕ (ItE × Ctx × Fin n) ⊕ (Ctx × Fin n × Bool) ⊕
    (Cp × Fin 3 × Ctx × Fin n) where
  toFun
    | .base l => .inl l
    | .pass ph f => .inr (.inl (ph, f))
    | .cellA b => .inr (.inr (.inl b))
    | .cellB fr b => .inr (.inr (.inr (.inl (fr, b))))
    | .cellC fr fs a => .inr (.inr (.inr (.inr (.inl (fr, fs, a)))))
    | .itE l c κ => .inr (.inr (.inr (.inr (.inr (.inl (l, c, κ))))))
    | .itB c κ jz => .inr (.inr (.inr (.inr (.inr (.inr (.inl (c, κ, jz)))))))
    | .cp ph w c κ => .inr (.inr (.inr (.inr (.inr (.inr (.inr (ph, w, c, κ)))))))
  invFun
    | .inl l => .base l
    | .inr (.inl (ph, f)) => .pass ph f
    | .inr (.inr (.inl b)) => .cellA b
    | .inr (.inr (.inr (.inl (fr, b)))) => .cellB fr b
    | .inr (.inr (.inr (.inr (.inl (fr, fs, a))))) => .cellC fr fs a
    | .inr (.inr (.inr (.inr (.inr (.inl (l, c, κ)))))) => .itE l c κ
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl (c, κ, jz))))))) => .itB c κ jz
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (ph, w, c, κ))))))) => .cp ph w c κ
  left_inv x := by cases x <;> rfl
  right_inv y := by
    rcases y with _ | ⟨_, _⟩ | _ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _⟩ <;> rfl

instance (n : ℕ) : Fintype (Lab n) := Fintype.ofEquiv _ (Lab.equiv n).symm

namespace Lab

variable {n : ℕ}

@[match_pattern] abbrev rev : Lab n := base .rev
@[match_pattern] abbrev dup : Lab n := base .dup
@[match_pattern] abbrev fin1 : Lab n := base .fin1
@[match_pattern] abbrev mi1 : Lab n := base .mi1
@[match_pattern] abbrev mi2 : Lab n := base .mi2
@[match_pattern] abbrev mj1 : Lab n := base .mj1
@[match_pattern] abbrev mj2 : Lab n := base .mj2
@[match_pattern] abbrev mj3 : Lab n := base .mj3
@[match_pattern] abbrev ri1 : Lab n := base .ri1
@[match_pattern] abbrev ri2 : Lab n := base .ri2
@[match_pattern] abbrev ri3 : Lab n := base .ri3
@[match_pattern] abbrev c1 : Lab n := base .c1
@[match_pattern] abbrev ce : Lab n := base .ce
@[match_pattern] abbrev cn : Lab n := base .cn
@[match_pattern] abbrev re1 : Lab n := base .re1
@[match_pattern] abbrev re2 : Lab n := base .re2
@[match_pattern] abbrev rn : Lab n := base .rn
@[match_pattern] abbrev rinc : Lab n := base .rinc
@[match_pattern] abbrev fin : Lab n := base .fin
@[match_pattern] abbrev done : Lab n := base .done
@[match_pattern] abbrev p1 (f : Bool) : Lab n := pass .head f
@[match_pattern] abbrev p1a (f : Bool) : Lab n := pass .lit f
@[match_pattern] abbrev p1b (f : Bool) : Lab n := pass .other f
@[match_pattern] abbrev c2 (b : Bool) : Lab n := cellA b
@[match_pattern] abbrev c3 (fr : Fin 4) : Lab n := cellB fr none
@[match_pattern] abbrev c4 (fr : Fin 4) (b : Bool) : Lab n := cellB fr (some b)
@[match_pattern] abbrev c5 (fr fs : Fin 4) : Lab n := cellC fr fs none
@[match_pattern] abbrev c6 (fr fs : Fin 4) (a : Bool) : Lab n := cellC fr fs (some a)
@[match_pattern] abbrev itA (c : Ctx) (κ : Fin n) : Lab n := itE .itA c κ
@[match_pattern] abbrev ls (c : Ctx) (κ : Fin n) : Lab n := itE .ls c κ
@[match_pattern] abbrev lj (c : Ctx) (κ : Fin n) : Lab n := itE .lj c κ
@[match_pattern] abbrev ji0 (c : Ctx) (κ : Fin n) : Lab n := itE .ji0 c κ
@[match_pattern] abbrev ji1 (c : Ctx) (κ : Fin n) : Lab n := itE .ji1 c κ
@[match_pattern] abbrev ji2 (c : Ctx) (κ : Fin n) : Lab n := itE .ji2 c κ
@[match_pattern] abbrev ji3 (c : Ctx) (κ : Fin n) : Lab n := itE .ji3 c κ
@[match_pattern] abbrev cp0 (w : Fin 3) (c : Ctx) (κ : Fin n) : Lab n := cp .drain w c κ
@[match_pattern] abbrev cp1 (w : Fin 3) (c : Ctx) (κ : Fin n) : Lab n := cp .back w c κ
@[match_pattern] abbrev cp2 (w : Fin 3) (c : Ctx) (κ : Fin n) : Lab n := cp .stop w c κ

end Lab

/-- **Two flags as a code:** $[z_0] + 2 [z_1]$ in `Fin 4`, where $[z]$ is $1$ for `true` and
$0$ for `false`. -/
def flagsOf (z₀ z₁ : Bool) : Fin 4 := ⟨(if z₀ then 1 else 0) + (if z₁ then 2 else 0), by
  cases z₀ <;> cases z₁ <;> decide⟩

/-- **Slot code of a bit pair in finite control:** `pairCode (a, b)` as an element of
`Fin 3`. -/
def codeOf (a b : Bool) : Fin 3 := ⟨pairCode (a, b), by cases a <;> cases b <;> decide⟩

/-- **The counter copied in copy phase `w`** of an item: `R` for $w = 0$, `S` for $w = 1$ and
`J` for $w = 2$. -/
def wStack (w : Fin 3) : K := if w.val = 0 then .R else if w.val = 1 then .S else .J

variable (g : GridRule)

/-- **Offset kind $0$**, as an element of `Fin g.nKinds`. -/
def κ0 : Fin g.nKinds := ⟨0, by simp [GridRule.nKinds]⟩

/-- **The next offset kind:** $\kappa + 1$ when it is below the number of offset kinds, and
$\kappa$ otherwise. -/
def nextK (κ : Fin g.nKinds) : Fin g.nKinds :=
  if h : κ.val + 1 < g.nKinds then ⟨κ.val + 1, h⟩ else κ

/-- **Station `κ` of a cell** with context `c`: the item label `itA c κ` when
$\kappa < B_0 + B_1$, and the end-of-cell label `ce` otherwise. -/
def station (c : Ctx) (κ : Fin g.nKinds) : Lab g.nKinds :=
  if κ.val < g.B₀ + g.B₁ then .itA c κ else .ce

/-- **The label after an item** of kind `κ`: the station of the next kind when $\kappa < B_0$
(a fixed vertex), and the ladder step `ls c κ` otherwise. -/
def after (c : Ctx) (κ : Fin g.nKinds) : Lab g.nKinds :=
  if κ.val < g.B₀ then station g c (nextK g κ) else .ls c κ

/-- **The label after copy phase `w`:** the copy of `S` for $w = 0$, the copy of `J` for
$w = 1$, and `after g c κ` for $w = 2$. -/
def cpNext (w : Fin 3) (c : Ctx) (κ : Fin g.nKinds) : Lab g.nKinds :=
  if w.val = 0 then .cp0 1 c κ else if w.val = 1 then .cp0 2 c κ else after g c κ

/-- **Descriptor code of an item:** `descCode` with the slot code, row flags and column flags
of `c`, the offset kind `κ` and the ladder flags `flagsOf jz jrz`. -/
def dOf (c : Ctx) (κ : Fin g.nKinds) (jz jrz : Bool) : ℕ :=
  g.descCode c.1.val c.2.1.val c.2.2.val κ.val (flagsOf jz jrz).val

/-- **The items machine.** The program, for the grid rule `g`, whose phases are listed in the
module documentation: it copies the input onto `P`, counts the clauses, the slots of the first
clause and the literal slots, writes the items of the grid cell by cell, reversed, onto `Buf`,
moves `Buf` onto `O` and halts at `done`. -/
def prog : Lab g.nKinds → TM2.Stmt Γ (Lab g.nKinds) Bool
  | .rev => moveB K.X K.T some id .rev .dup
  | .dup =>
    .peek K.T (fun _ o => o.isSome) <| .branch id
      (.pop K.T (fun _ o => o.getD false) <| .push K.X id <| .push K.P id <|
        .goto fun _ => .dup)
      (.goto fun _ => .p1 true)
  | .p1 f =>
    .peek K.X (fun _ o => o.isSome) <| .branch id
      (.pop K.X (fun _ o => o.getD false) <| .branch id
        (.goto fun _ => .p1a f) (.goto fun _ => .p1b f))
      (.goto fun _ => .fin1)
  | .p1a f =>
    .pop K.X (fun s _ => s) <|
      if f then pushList K.Kc [true, true, true] <| .push K.V (fun _ => true) <|
        .goto fun _ => .p1 f
      else pushList K.Kc [true, true] <| .goto fun _ => .p1 f
  | .p1b f =>
    .pop K.X (fun _ o => o.getD false) <| .branch id
      (if f then .push K.V (fun _ => true) <| .push K.Kc (fun _ => true) <| .goto fun _ => .p1 f
        else .goto fun _ => .p1 f)
      (.push K.M (fun _ => true) <| .goto fun _ => .p1 false)
  | .fin1 => incr K.Kc true .mi1
  | .mi1 => xfer K.M [⟨K.Rr, true⟩, ⟨K.Tmp, true⟩] .mi1 .mi2
  | .mi2 => xfer K.Tmp [⟨K.M, true⟩] .mi2 .mj1
  | .mj1 => xfer K.Kc [⟨K.Jr, true⟩, ⟨K.Tmp, true⟩] .mj1 .mj2
  | .mj2 => xfer K.Tmp [⟨K.Kc, true⟩] .mj2 .mj3
  | .mj3 => .pop K.Jr (fun s _ => s) <| .goto fun _ => .ri1
  | .ri1 => xfer K.S [] .ri1 .ri2
  | .ri2 => xfer K.V [⟨K.Sr, true⟩, ⟨K.Tmp, true⟩] .ri2 .ri3
  | .ri3 => xfer K.Tmp [⟨K.V, true⟩] .ri3 .c1
  | .c1 =>
    .peek K.R (fun _ o => o.isSome) <| .branch id
      (.goto fun _ => .c2 false) (.goto fun _ => .c2 true)
  | .c2 b =>
    .peek K.Rr (fun _ o => o.isSome) <| .branch id
      (.goto fun _ => .c3 (flagsOf b false)) (.goto fun _ => .c3 (flagsOf b true))
  | .c3 fr =>
    .peek K.S (fun _ o => o.isSome) <| .branch id
      (.goto fun _ => .c4 fr false) (.goto fun _ => .c4 fr true)
  | .c4 fr b =>
    .peek K.Sr (fun _ o => o.isSome) <| .branch id
      (.goto fun _ => .c5 fr (flagsOf b false)) (.goto fun _ => .c5 fr (flagsOf b true))
  | .c5 fr fs =>
    if fr.val % 2 = 1 ∨ fs.val % 2 = 1 then .goto fun _ => station g (0, fr, fs) (κ0 g)
    else .pop K.P (fun _ o => o.getD false) <| .branch id
      (.goto fun _ => .c6 fr fs true) (.goto fun _ => .c6 fr fs false)
  | .c6 fr fs a =>
    .pop K.P (fun _ o => o.getD false) <| .branch id
      (.goto fun _ => station g (codeOf a true, fr, fs) (κ0 g))
      (.goto fun _ => station g (codeOf a false, fr, fs) (κ0 g))
  | .itA c κ =>
    .peek K.J (fun _ o => o.isSome) <| .branch id
      (.goto fun _ => .itB c κ false) (.goto fun _ => .itB c κ true)
  | .itB c κ jz =>
    .peek K.Jr (fun _ o => o.isSome) <| .branch id
      (pushList K.Buf (unary (dOf g c κ jz false)) <| .goto fun _ => .cp0 0 c κ)
      (pushList K.Buf (unary (dOf g c κ jz true)) <| .goto fun _ => .cp0 0 c κ)
  | .cp0 w c κ => xfer (wStack w) [⟨K.Buf, true⟩, ⟨K.Tmp, true⟩] (.cp0 w c κ) (.cp1 w c κ)
  | .cp1 w c κ => xfer K.Tmp [⟨wStack w, true⟩] (.cp1 w c κ) (.cp2 w c κ)
  | .cp2 w c κ => .push K.Buf (fun _ => false) <| .goto fun _ => cpNext g w c κ
  | .ls c κ => decr K.Jr (.ji0 c (nextK g κ)) (.lj c κ)
  | .lj c κ => incr K.J true (.itA c κ)
  | .ji0 c κ => xfer K.J [] (.ji0 c κ) (.ji1 c κ)
  | .ji1 c κ => xfer K.Kc [⟨K.Jr, true⟩, ⟨K.Tmp, true⟩] (.ji1 c κ) (.ji2 c κ)
  | .ji2 c κ => xfer K.Tmp [⟨K.Kc, true⟩] (.ji2 c κ) (.ji3 c κ)
  | .ji3 c κ => .pop K.Jr (fun s _ => s) <| .goto fun _ => station g c κ
  | .ce => decr K.Sr .re1 .cn
  | .cn => incr K.S true .c1
  | .re1 =>
    .peek K.R (fun _ o => o.isSome) <| .branch id
      (.pop K.P (fun s _ => s) <| .goto fun _ => .re2) (.goto fun _ => .rn)
  | .re2 => .pop K.P (fun s _ => s) <| .goto fun _ => .rn
  | .rn => decr K.Rr .fin .rinc
  | .rinc => incr K.R true .ri1
  | .fin => moveB K.Buf K.O some id .fin .done
  | .done => .halt

/-! ### The main-phase configuration -/

/-- **Main-phase contents:** the slot stack, the values of the nine counters and the reversed
output buffer; the input, reversal, scratch and output stacks are empty (`MS.stk`). -/
@[ext] structure MS where
  /-- Remaining slot bits, on `P`. -/
  P : List Bool
  /-- Number of clauses, on `M`. -/
  m : ℕ
  /-- Slots per clause, on `V`. -/
  V : ℕ
  /-- Ladder length, on `Kc`. -/
  k : ℕ
  /-- Current row, on `R`. -/
  r : ℕ
  /-- Rows left after the current one, on `Rr`. -/
  rr : ℕ
  /-- Current column, on `S`. -/
  s : ℕ
  /-- Columns left after the current one, on `Sr`. -/
  sr : ℕ
  /-- Current ladder index, on `J`. -/
  j : ℕ
  /-- Ladder indices left after the current one, on `Jr`. -/
  jr : ℕ
  /-- Reversed output so far, on `Buf`. -/
  buf : List Bool

/-- **The stacks of a main-phase configuration:** `P` on `P`, each counter in unary
(`cnt true`) on its stack, the buffer on `Buf`, and the other stacks empty. -/
def MS.stk (σ : MS) : (k : K) → List (Γ k)
  | .X => []
  | .T => []
  | .P => σ.P
  | .M => cnt true σ.m
  | .V => cnt true σ.V
  | .Kc => cnt true σ.k
  | .R => cnt true σ.r
  | .Rr => cnt true σ.rr
  | .S => cnt true σ.s
  | .Sr => cnt true σ.sr
  | .J => cnt true σ.j
  | .Jr => cnt true σ.jr
  | .Tmp => []
  | .Buf => σ.buf
  | .O => []

end MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Grid.ItemsMachine
